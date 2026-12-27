import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35752 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359063) (lf 7010501426313609642016) (lf 90119)) (node (lf 88858040197222780681601030) (lf 8043591158634331406380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 9298140900131284402234) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 6789095451536813932558) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 8925921287) (lf 8560118002699601379364) (lf 1646761)) (node (lf 1433647) (lf 8486313017503677579310) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 119853210615886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 5682272796012252938260) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 126452763508790) (lf 999900278654730296) (lf 12013756563)) (node (lf 101716973740197) (lf 837768490630168628) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762026697) (lf 1130525562193559572) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130745) (lf 8191291198819703324692) (lf 16712130745) (lf 16712130745))) (node (node (lf 14832378005) (lf 1117009264881107028) (lf 8560280156475442823248) (lf 14832378005)) (node (lf 34638576148527) (lf 15435874358) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 7674521151578461880332) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195157) (lf 7231979443291280621590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3473761) (lf 7969786161343779700768) (lf 1597575)) (node (lf 3825541157) (lf 8855274919476792344620) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 16643981390) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056395) (lf 7305631307199385174030) (lf 2056395) (lf 2056395))) (node (node (lf 9887652990688889487364) (lf 1080958476085460999) (lf 8117396146029278461990) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 8855274920576303972398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834406084) (lf 981901273442500692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 6125039689778361270292) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 1135009369739460666) (lf 8191345261806441168952) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 9371783757939645825076) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 1130525564072607792) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 8117261029244364079126) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 1080983766396960858) (lf 4228128783) (lf 4228128783)) (node (lf 1564857) (lf 1117009263874179126) (lf 1564857) (lf 1564857)) (node (lf 15637979301) (lf 8560036924712169029644) (lf 15637979301) (lf 15637979301)) (node (lf 3162407) (lf 8117540252421261557782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3441009) (lf 7674701306558673305632) (lf 1613957)) (node (lf 1400875) (lf 1035922479140945964) (lf 1400875) (lf 1400875)) (node (lf 131955422724240) (lf 138552827412566) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584211023) (lf 8191147080333092323342) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 837768490630152197) (lf 8117540261217354580006) (lf 1140973581)) (node (lf 132503030849709) (lf 95663954706478) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 8855419057754612645974) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007253) (lf 747678906030800916) (lf 2007253) (lf 2007253))) (node (node (lf 3825475609) (lf 16644087928) (lf 1044957166320730172) (lf 3825475609)) (node (lf 12416622745) (lf 8043735278220454035508) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 1130525565012131902) (lf 16980353243) (lf 16980353243)) (node (lf 17114783967) (lf 738672806287671318) (lf 17114783967) (lf 17114783967))) (node (node (lf 1318945) (lf 1080990363332509798) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 1135033558256894006) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365787996358) (lf 8191246158425383026700) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3408183) (lf 8191093043734633545754) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598041) (lf 3187075) (lf 8560226086891635212320) (lf 598041)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 139653412798566) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 8191210130727875624974) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940557) (lf 1135006071070359604) (lf 8117423173124600873008) (lf 14026940557)) (node (lf 3959840787) (lf 9298122879135705120814) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 9298276025712291807322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 7674674278363839266836) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404369013426299748362) (lf 126452897726542) (lf 7674737355146901635140) (lf 10404369013426299748362)) (node (lf 105015911276699) (lf 1080962874132398132) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 6493893502061884063756) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 7969786155846221561878) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 1144052852743716988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 981886979388588090) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 5903633721598635327502) (lf 15638257865) (lf 15638257865)) (node (lf 3244349) (lf 999883785980313626) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 6494001599448057430048) (lf 155659)) (node (lf 127005338427555) (lf 9150395803058917769260) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1135009369001033786) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 7305604285601620901902) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 837764097616855084) (lf 7969849213937586257956) (lf 1812045835)) (node (lf 34637904994319) (lf 837765192095285294) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 1144034160575987790) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 6789077440436839301140) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 138547391594550) (lf 8191210153817619808312) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 98962489393204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117012018962530456) (lf 1130524462816133142) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16712016057) (lf 8191345242015231868948) (lf 16712016057) (lf 16712016057))) (node (node (lf 990879889287708812) (lf 1144030862645379156) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705583) (lf 17046683702) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 6493974566855176880140) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326229) (lf 8191210135125922136086) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3408231) (lf 828750296393383968) (lf 1335443)) (node (lf 7046897705) (lf 116559775957036) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 119860995244116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 8191075022739054264334) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 810743599364210734) (lf 882796790993616934) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 116559910174766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002017000365523092) (lf 9298140914424935563348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389599349) (lf 7010483405318030360596) (lf 8389599349) (lf 8389599349))) (node (node (lf 83573018345606) (lf 14228168788) (lf 990896377800671292) (lf 83573018345606)) (node (lf 93696104730988573316399126) (lf 119858847760436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 1130525564609478712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347516) (lf 6493974572352735019030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228079639) (lf 1117012563415990362) (lf 4228079639) (lf 4228079639)) (node (lf 1515697) (lf 1117010363385823286) (lf 1515697) (lf 1515697)) (node (lf 129757942939812) (lf 8191147079233580695564) (lf 129757942939812) (lf 129757942939812)) (node (lf 3408175) (lf 8560280124589605617686) (lf 3408175) (lf 3408175)))) (node (node (node (lf 319495) (lf 3359091) (lf 8560145022098342395936) (lf 319495)) (node (lf 11745468587) (lf 8855392013067104190508) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 7674674275065304383502) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 12080685108) (lf 7010591507102250238000) (lf 2214731789)) (node (lf 11879686313) (lf 1135002771931119662) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 1035945568885276758) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 8560036929110215540756) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 16912449543) (lf 8191246185913173721150) (lf 10805780631)) (node (lf 16711622825) (lf 9371900851529957670964) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034775) (lf 1130524466708447312) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114587327) (lf 6789149499130388987926) (lf 17114587327) (lf 17114587327))) (node (node (lf 1319065) (lf 1135033558861054054) (lf 1319065) (lf 1319065)) (node (lf 13490495683) (lf 12482887738) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720617126) (lf 8560262104693537964044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178809) (lf 8560036932408750424090) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253511) (lf 3416479) (lf 8191345248612301635616) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1144008871808598060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 8191237152325639897102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 1144013270459334708) (lf 8191246178216592326704) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 9150566940944269787182) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1144040757645852768) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723990) (lf 8560117993903508357140) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14698111115) (lf 138546787237895) (lf 7969930297422576746566) (lf 14698111115)) (node (lf 1126004372998078618) (lf 9372080995515052818484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 8190993956846249820172) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 828744798835245078) (lf 3178761) (lf 3178761))) (node (node (lf 11342749859) (lf 6862972516317008347180) (lf 11342749859) (lf 11342749859)) (node (lf 1646665) (lf 1135009369000886330) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 675618013457858574) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 8117423161029972967450) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 7969741125347505913888) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 11543167020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 9298276008120105762874) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 8191048001141289992206) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 11543830572) (lf 8191327236412815376420) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 981880382318624814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007239381) (lf 139646433230926) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023669) (lf 8191029990041315360788) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645284720644) (lf 12483338298) (lf 7674737348549831868472) (lf 10182981059645284720644)) (node (lf 1098979476296204436) (lf 102266661453876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357961290) (lf 1130522264061280282) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 6493947550754970746902) (lf 1024123) (lf 1024123))) (node (node (lf 120957017686156) (lf 117656804655190) (lf 120957017686156) (lf 120957017686156)) (node (lf 8523341879) (lf 126450682937398) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 8560009903114404757516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 7674737329858134196246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3539303) (lf 8191183119025716002848) (lf 1089541)) (node (lf 15637749927) (lf 126455380754476) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 136353669906516) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974509) (lf 7305658328797149446158) (lf 1974509) (lf 1974509))) (node (node (lf 43433863553039) (lf 11678048302) (lf 7674701309857208188966) (lf 43433863553039)) (node (lf 62125695688745) (lf 126455514972206) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106488855) (lf 1144030862041153620) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8191075026037589147668) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 14630821978) (lf 972891874627551292) (lf 1253401)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 120952923586620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 7231844335302459260950) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375858203) (lf 1144034161180262490) (lf 6375858203) (lf 6375858203)) (node (lf 4765294659) (lf 1117012562409111606) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 8560117989505461846028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 720660606801412122) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3506547) (lf 7674737335355692335136) (lf 1368199)) (node (lf 11745452195) (lf 963864884700430380) (lf 11745452195) (lf 11745452195)) (node (lf 5839151171) (lf 15435874400) (lf 5839151171) (lf 5839151171)) (node (lf 16175194343) (lf 936826793187835918) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 954862085975212084) (lf 8560118009296671146032) (lf 5436088337)) (node (lf 132503030833297) (lf 954858784957300782) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 9150666042126304673878) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7231916391796985692180) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 116557292929102) (lf 8191291221909447508030) (lf 12416393365)) (node (lf 34638710399003) (lf 8855401024664405458996) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001999) (lf 999917871176597592) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089209) (lf 7674593214670058078230) (lf 2089209) (lf 2089209))) (node (node (lf 11208532131) (lf 1135039056553410672) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 12483035194) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 5903624714399380570126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309881) (lf 7969786158045244817434) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3539325) (lf 8560036937906308562980) (lf 1253509)) (node (lf 130304007577765) (lf 9372080991117006307372) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 1080980466318344270) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 7969930266636251168782) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570256915) (lf 1105974) (lf 8117540266714912718896) (lf 5570256915)) (node (lf 31339638579221) (lf 1080959575597514798) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 1144052852273938528) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305946681) (lf 1044916484390223892) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 981886983751221386) (lf 963886877550231636) (lf 8191327255104513048646) (lf 981886983751221386)) (node (lf 33539064504365) (lf 1116994970222805046) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 6493920523659648335884) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 8117396137233185439766) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 8486285994806401679404) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 9150539925943575281722) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 7674521152677973508110) (lf 16175145161) (lf 16175145161)) (node (lf 3359055) (lf 7969930273233320935450) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 792721499374354464) (lf 1597573)) (node (lf 3288670247) (lf 1144008871808253996) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 14630469710) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 6789122473134578204686) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 954857688062918700) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 105015240155279) (lf 1135002771930923054) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704738771093) (lf 8043744303011894837332) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056439) (lf 7674539170375017906196) (lf 2056439) (lf 2056439))) (node (node (lf 12147957909) (lf 102263507648570) (lf 8560226100085774745656) (lf 12147957909)) (node (lf 34638441930791) (lf 8043618184630142189620) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 1130524463487221792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 7231817313704694988822) (lf 2072827) (lf 2072827))) (node (node (lf 6375612443) (lf 1144031962157006934) (lf 6375612443) (lf 6375612443)) (node (lf 17114325167) (lf 963886874261880886) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 8191093036038052151308) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 7969930271034297679894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3457387) (lf 972865486348320800) (lf 565253)) (node (lf 12416589993) (lf 139649520484396) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192721) (lf 14362083414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 7231916388498450808846) (lf 16980484269) (lf 16980484269))) (node (node (lf 79174434898054) (lf 1135002772669693998) (lf 8191246172719034187814) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 139649654702126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038389123694614) (lf 9298239993616737894484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 8191093040436098662420) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 15436144742) (lf 990910671452045372) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 981883680853704756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605909) (lf 972881979761164350) (lf 68725718605909) (lf 68725718605909)) (node (lf 14093884496544902398014) (lf 8117288050842128351254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858191) (lf 131950455947360) (lf 6375858191) (lf 6375858191)) (node (lf 13624729795) (lf 131948912312374) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8191210129628363997196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326257) (lf 7674566195271317061658) (lf 3326257) (lf 3326257)))) (node (node (node (lf 335879) (lf 3424633) (lf 8560181050895361425440) (lf 335879)) (node (lf 12550758539) (lf 8486484153190006341676) (lf 12550758539) (lf 12550758539)) (node (lf 14295916739) (lf 17046683744) (lf 14295916739) (lf 14295916739)) (node (lf 16040911023) (lf 7305766415188206534670) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 1035926879268028468) (lf 999895880608219184) (lf 11879456911)) (node (lf 1466419) (lf 8043744282121173909550) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1080983764853325914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8191147083631627206676) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 119855827861582) (lf 8560262132181328658494) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 8855419039062914973748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338127) (lf 5460875833932270125068) (lf 6510338127) (lf 6510338127)) (node (lf 2040049) (lf 8560036930209727168534) (lf 2040049) (lf 2040049))) (node (node (lf 12013854883) (lf 1135043454465704056) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 138550948364346) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757367775272) (lf 7674512145478718750734) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473723) (lf 7674674281662374150170) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3441023) (lf 8560081973902582349860) (lf 1384593)) (node (lf 8707655931444491223180) (lf 7822230230848925761582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995510293) (lf 981902372551442510) (lf 51132995510293) (lf 51132995510293)) (node (lf 8892402629997261095088) (lf 8191327224318187470862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 117656670355510) (lf 8560289146082511536176) (lf 14161191059)) (node (lf 33538661720085) (lf 9298194936729743179822) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043093) (lf 1130525561656688652) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872496543863466033208) (lf 8191237155624174780436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403094669) (lf 1080980467727859796) (lf 8117540284307098763344) (lf 10403094669)) (node (lf 1423171021246464044) (lf 14227767350) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 17047478490) (lf 6051207673089068548108) (lf 17047478490) (lf 17047478490)) (node (lf 3260685) (lf 936831191234347030) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 9371909862027747311674) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 8559964868217642598414) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490127) (lf 8191345245313766752282) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 7674584212968361459744) (lf 155655)) (node (lf 88859811084653856798556166) (lf 810742497369554988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 9371927876426256826426) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 693632411967373326) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 139647037456389) (lf 855774093315112996) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 8855247898978539700270) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237843) (lf 1080983764853276750) (lf 121510599237843) (lf 121510599237843)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 126452897726518) (lf 1044936275599523896) (lf 14161240211)) (node (lf 101716973625493) (lf 12080037940) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762026649) (lf 137998776107030) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712114393) (lf 8560226080294565445652) (lf 16712114393) (lf 16712114393))) (node (node (lf 14832377997) (lf 1135023663256404052) (lf 8560289163674697580624) (lf 14832377997)) (node (lf 4228341815) (lf 16107044918) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 8191029985643268849676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 7674701301061115166742) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3490145) (lf 8117360113933724549152) (lf 1204363)) (node (lf 7046766629) (lf 9150422824656682041388) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 16912449614) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056363) (lf 7674566188674247294990) (lf 2056363) (lf 2056363))) (node (node (lf 1206973497100812292) (lf 1116987274514333740) (lf 8191183122324250886182) (lf 1206973497100812292)) (node (lf 8781505959783715651750) (lf 9297996778346138517550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117540287063797563540) (lf 8486484175180238897236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 8560280143281303289912) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 12080234548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1130507972423172152) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 8191048005539336503318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375612431) (lf 1117012562409111557) (lf 6375612431) (lf 6375612431)) (node (lf 1564849) (lf 1135023662652096566) (lf 1564849) (lf 1564849)) (node (lf 15906414757) (lf 6789194529629104635916) (lf 15906414757) (lf 15906414757)) (node (lf 3227943) (lf 8191327228716233981974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3457393) (lf 7969849211738563002400) (lf 1105927)) (node (lf 3154485291) (lf 1080958476085739564) (lf 3154485291) (lf 3154485291)) (node (lf 16107839632) (lf 139652339056726) (lf 16107839632) (lf 16107839632)) (node (lf 7584210991) (lf 8560081961807954444302) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 837768495663366196) (lf 8191345251910836518950) (lf 2214731791)) (node (lf 11879702697) (lf 1035923578652573742) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 9150566962934502342742) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 7010510426915794632724) (lf 2007221) (lf 2007221))) (node (node (lf 5972959257) (lf 16644104312) (lf 7674728344649111994430) (lf 5972959257)) (node (lf 16711622837) (lf 954862083492184116) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 1130525565414785092) (lf 16980353237) (lf 16980353237)) (node (lf 17114783935) (lf 7674584207470803320854) (lf 17114783935) (lf 17114783935))) (node (node (lf 6509830169) (lf 1080990363466727526) (lf 6509830169) (lf 6509830169)) (node (lf 11953868501719538221060) (lf 1144040757645852726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 8191291194421656813580) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3424567) (lf 6494001596149522546714) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3219847) (lf 8117540257918819696672) (lf 598057)) (node (lf 33538393350157) (lf 1035922479141093420) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 136355548954736) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 8560145012202737745934) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1135006071204577332) (lf 8191210149419573297200) (lf 11879587985)) (node (lf 12550840499) (lf 981880382721572910) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 9372063002007264231514) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 7969822183543728963604) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 131950455947342) (lf 8191246189211708604484) (lf 12550627475)) (node (lf 105015911211163) (lf 1135006070466150452) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 6789041407241773760524) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 8117360108436166410262) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 1144052852877934716) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 102261024473146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 6124994650483552600078) (lf 15638257833) (lf 15638257833)) (node (lf 3277117) (lf 7231979445490303877146) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 6789149504627947126816) (lf 286731)) (node (lf 783718705347707014) (lf 9297969755648862617644) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 1144016568389992506) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 7674539167076483022862) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 11543085061) (lf 8191210142822503530532) (lf 1812062219)) (node (lf 34637770711055) (lf 11677384750) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330785941) (lf 126450683084878) (lf 121510330785941) (lf 121510330785941)) (node (lf 811059) (lf 7010438369321756573716) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 138547525812278) (lf 8560145035292481929272) (lf 10182836929063844724740)) (node (lf 1098979476296319124) (lf 1080962874132054068) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117012018962432152) (lf 1130525562327777302) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16711884985) (lf 8560280123490093989908) (lf 16711884985) (lf 16711884985))) (node (node (lf 120957017735316) (lf 981902375437156438) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341883) (lf 116553870327862) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800609) (lf 7010483400919983849484) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 8560145016600784257046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3424615) (lf 7010591498306157215776) (lf 1597587)) (node (lf 11342766245) (lf 117659287601196) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 14227865684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389533805) (lf 8560009904213916385294) (lf 8389533805) (lf 8389533805))) (node (node (lf 11611021453) (lf 95666571755566) (lf 990883183661121574) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 1035944469373648980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121131093) (lf 7231844334202947633172) (lf 8121131093) (lf 8121131093))) (node (node (lf 963853893275631750) (lf 14228185172) (lf 999903577189630012) (lf 963853893275631750)) (node (lf 1515577) (lf 12080382004) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 104460248924220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675216444) (lf 6789122477532624715798) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6375563287) (lf 1135026961791287386) (lf 6375563287) (lf 6375563287)) (node (lf 1515681) (lf 1135024762163740726) (lf 1515681) (lf 1515681)) (node (lf 134155989450916) (lf 8560081960708442816524) (lf 134155989450916) (lf 134155989450916)) (node (lf 3440943) (lf 8560289131788860375062) (lf 3440943) (lf 3440943)))) (node (node (node (lf 581639) (lf 3391859) (lf 7305793446681575456800) (lf 581639)) (node (lf 11611234467) (lf 9150539918246993887276) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 136354072559706) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 8191183109130111352846) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 12080021511) (lf 7674674293757002055728) (lf 3288473613)) (node (lf 132503030833321) (lf 1144009971320078382) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 1080981565830070358) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 6789194534027151147028) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 16912539772) (lf 8560181067388035842110) (lf 12416393367)) (node (lf 16711622809) (lf 8043744285419708792884) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034767) (lf 1130525566220091472) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 747680005542428694) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319057) (lf 1135033558995271782) (lf 1319057) (lf 1319057)) (node (lf 14295802051) (lf 116560715481146) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 8191345237617185357836) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 6789194537325686030362) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3441021) (lf 8560280130087163756576) (lf 1384583)) (node (lf 97318390292621) (lf 9298194935630231552044) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076883) (lf 139654620758136) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194321) (lf 7674737325460087685134) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 102263507337270) (lf 7969930285327948841008) (lf 1204243)) (node (lf 12550824083) (lf 9298140893534214635566) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 1117024657037197408) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 855765297222090772) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 138547525812302) (lf 8117504250012521594950) (lf 14698373275)) (node (lf 1126004372998013082) (lf 12482723894) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376054863) (lf 8559928838321111941132) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7010591492808599076886) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1144016568389845050) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 7010438366023221690382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 8191210137324945391642) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 8191102054232423186464) (lf 1138821)) (node (lf 1035923583015338118) (lf 963864884029079596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9372080998813587701818) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 8559982882616152113166) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 94566926106668) (lf 6789194543922755797030) (lf 11476770955)) (node (lf 97318524510375) (lf 95663954509870) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510599237781) (lf 1135043453861691470) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056437) (lf 8559964871516177481748) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 12483354682) (lf 8191246182614638837816) (lf 12147925139)) (node (lf 34638441930803) (lf 837768491972378676) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825608357357961242) (lf 1130524463084568602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 6789095455934860443670) (lf 1040507) (lf 1040507))) (node (node (lf 2214813719) (lf 1080981567373705302) (lf 2214813719) (lf 2214813719)) (node (lf 8523341871) (lf 131948912164918) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517664) (lf 7231862344203410636812) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522847) (lf 8117459187627968741398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3309929) (lf 8560118000500578123808) (lf 106501)) (node (lf 11879653541) (lf 131952938975276) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 138552693194836) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 8117315068041846112270) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301985295) (lf 95666571952174) (lf 8117423167627042734118) (lf 5301985295)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151174) (lf 8855473099850629562452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 8560009907512451268628) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 14630838362) (lf 990906273405468732) (lf 1677910037)) (node (lf 66524279136297) (lf 138550545711156) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 138003473989692) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 7305631311597431685142) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 126452897726560) (lf 4228046863) (lf 4228046863)) (node (lf 13356277955) (lf 1135026961187029046) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 936825693676208140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 7010483408616565243930) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3252619) (lf 7969885240535582031904) (lf 1630343)) (node (lf 12550791339) (lf 8855401020266358947884) (lf 12550791339) (lf 12550791339)) (node (lf 5839151123) (lf 16107044960) (lf 5839151123) (lf 5839151123)) (node (lf 17114734831) (lf 990869989521588238) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 954862086109429812) (lf 855780690384879664) (lf 5436219409)) (node (lf 16174686377) (lf 8855392014166615818286) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 9298239994716249522262) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 7674638249566820237332) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 117656670355534) (lf 8560226103384309628990) (lf 14563877013)) (node (lf 32439015923739) (lf 9371909858729212428340) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 1130525566756962392) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089201) (lf 7969741119849947774998) (lf 2089201) (lf 2089201))) (node (node (lf 11476967587) (lf 1144046255673950320) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 126456320278586) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 6493920524759159963662) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8191147086930162090010) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3359103) (lf 6789194542823244169252) (lf 1384581)) (node (lf 130304007577741) (lf 810743594062610478) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 1117009263874179150) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175145169) (lf 8117504219226196017166) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 8926117942) (lf 8191327243009885143088) (lf 10134659219)) (node (lf 33538930286629) (lf 1135002771931267118) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 9298276032309361573990) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 7674701299961603538964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797013) (lf 116557293027412) (lf 8560262136579375169606) (lf 10805797013)) (node (lf 68723570860085) (lf 1135009369000722486) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943790294) (lf 7674512144379207122956) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326217) (lf 8191183113528157863958) (lf 3326217) (lf 3326217))) (node (node (lf 11611218085) (lf 9297942734051098345516) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 8043744288718243676218) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 7969669057857863204878) (lf 16175145129) (lf 16175145129)) (node (lf 3408207) (lf 8191291202118238208026) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 7010555469509138186272) (lf 1138823)) (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 119860392116362) (lf 786510) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056431) (lf 720654009731645454) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 828753594928267302) (lf 13624270987)) (node (lf 96218744414351) (lf 1144009971319881774) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 963886874932985940) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 8191048004439824875540) (lf 2023635) (lf 2023635))) (node (node (lf 14295441557) (lf 1080966174076698682) (lf 8117540271112959230008) (lf 14295441557)) (node (lf 34638441930775) (lf 837768493180338228) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350227) (lf 1130525562998865952) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 7305604289999667413014) (lf 2089211) (lf 2089211))) (node (node (lf 2214780943) (lf 119855693693018) (lf 2214780943) (lf 2214780943)) (node (lf 140200551866543) (lf 981901273039798326) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 6494001588452941152268) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 8117504223624242528278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3285391) (lf 990879885126238240) (lf 1155205)) (node (lf 15637815465) (lf 963864884029276204) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226540187664) (lf 126458199326806) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999))) (node (node (lf 95667176464518) (lf 1144009971790233646) (lf 8560181054193896308774) (lf 95667176464518)) (node (lf 11216124826914795094032) (lf 954858784151945262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 9372026969911710318676) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 8560027921910960783380) (lf 2072821) (lf 2072821))) (node (node (lf 2214797333) (lf 16107217008) (lf 999917870841004092) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 1080962874132250676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057749) (lf 990896378270679102) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544365527102) (lf 8191075027137100775446) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613844508694) (lf 136348368306272) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14161600707) (lf 138546787385398) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8560145011103226118156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391797) (lf 8117288053041151606810) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598023) (lf 3449251) (lf 7969930276531855818784) (lf 598023)) (node (lf 6862972516324592599178) (lf 8855419034664868462636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 131956831289446) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 7674701296663068655630) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 1080962875541815348) (lf 1044931877553012784) (lf 14026940559)) (node (lf 3691421747) (lf 963865984212058158) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1135026961187078234) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 8926265422) (lf 8191345265104976052286) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 9298140896832749518900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523620447) (lf 5534662810227242549260) (lf 8523620447) (lf 8523620447)) (node (lf 139654890193136) (lf 6789194535126662774806) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 12013887651) (lf 1135043454599921784) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 139650460008506) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605859799080) (lf 8191020979543525720078) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3506491) (lf 8191183115727181119514) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3473791) (lf 7010591500505180471332) (lf 1646737)) (node (lf 1062946280693907596) (lf 7896017207143898185774) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 117654187327566) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 8560262105793049591822) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 119855827861558) (lf 855785088431390776) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 9298239972726016966702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764505) (lf 1130525561790906382) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872496543862660726840) (lf 8560172037099036901396) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14832328853) (lf 1080980467862077524) (lf 8191327260602071187536) (lf 14832328853)) (node (lf 1423205656064114740) (lf 14362001462) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 17047478486) (lf 6124994649384040972300) (lf 17047478486) (lf 17047478486)) (node (lf 3293453) (lf 990874387568099350) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 981886979791339578) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 5903651735997144842254) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 8560289133987883630618) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 8191093047033168429088) (lf 286727)) (node (lf 88859811120685952419553286) (lf 8486313016404165951532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 1035930175722487866) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 7010456380421731205134) (lf 1007727) (lf 1007727))) (node (node (lf 1138699) (lf 783720902088310828) (lf 936838887815741476) (lf 1138699)) (node (lf 34637904994343) (lf 9297969756748374245422) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530437) (lf 1117012562409111630) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 131950321729590) (lf 7674701319752812838968) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 98961281433652) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117012018962530504) (lf 1130517865746268182) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16712114361) (lf 8191327227616722354196) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832279693) (lf 1135023663390621780) (lf 8191345279398627213400) (lf 14832279693)) (node (lf 69823216705591) (lf 16643981366) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 8559964867118130970636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 7969849206241004863510) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8191147090228696973344) (lf 1335435)) (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 17046683726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 7969714093854136991758) (lf 1663147) (lf 1663147))) (node (node (lf 1206988890464952324) (lf 1135001673023848492) (lf 8560118003799113007142) (lf 1206988890464952324)) (node (lf 8781442908838841073806) (lf 9371783754641110941742) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406036) (lf 8855419056655101018196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1126035163149123762) (lf 6789122476433113088020) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 5838921751) (lf 1089614) (lf 8560289150480558047288) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 882806688678707256) (lf 122610245066907) (lf 122610245066907)) (node (lf 68726792364093) (lf 8559982887014198624278) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375858209) (lf 1117012563281772634) (lf 6375858209) (lf 6375858209)) (node (lf 1564833) (lf 1144030862041055286) (lf 1564833) (lf 1564833)) (node (lf 134156258181316) (lf 7010555458514021908492) (lf 134156258181316) (lf 134156258181316)) (node (lf 3457325) (lf 8560262110191096102934) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3482023) (lf 8117423164328507850784) (lf 122887)) (node (lf 3959791659) (lf 8043735273822407524396) (lf 3959791659) (lf 3959791659)) (node (lf 131955422724240) (lf 14630518874) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523735143) (lf 828740400788733966) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 837768490630152199) (lf 8560289140584953397286) (lf 3288473615)) (node (lf 11879702673) (lf 1080959575597367342) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 7674593213570546450452) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 16912449541) (lf 7674737351848366751806) (lf 5973155865)) (node (lf 136901614280873) (lf 8855392017465150701620) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553297944788) (lf 1130525565549002822) (lf 138553297944788) (lf 138553297944788)) (node (lf 17114718431) (lf 8191093041535610290198) (lf 17114718431) (lf 17114718431))) (node (node (lf 6509830161) (lf 1117019160351539302) (lf 6509830161) (lf 6509830161)) (node (lf 1459212463588810756) (lf 1135043453861691446) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071984270166769830) (lf 8560226075896518934540) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506487) (lf 7010510430214329516058) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 8191327234213792120864) (lf 79791760605869320014184452)) (node (lf 59927477755949) (lf 1080958476085887020) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 138554572243056) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 7305793436785970806798) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 8560145030894435418160) (lf 14027071633)) (node (lf 12148170915) (lf 8486484154289517969454) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 9372081016405773746266) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 8117396136133673811988) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 136348368306254) (lf 8191291225207982391364) (lf 14698111123)) (node (lf 102816351084699) (lf 1144013269855109172) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087631) (lf 7010402336126691033100) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 6641611587432091074604) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575462789254) (lf 1080966172667134010) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803303) (lf 6493929531958414721038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309885) (lf 7674701303260138422298) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 7010510433512864399392) (lf 548875)) (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 9298239979323086733370) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 7969687072256372719630) (lf 811051) (lf 811051))) (node (node (lf 2885804043) (lf 11543814188) (lf 8191246171619522560036) (lf 2885804043)) (node (lf 91277957943850287122169894) (lf 95662746550318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 117112149942421) (lf 131948912312398) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 7674521155976508391444) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 139646903238710) (lf 7969876246530466807864) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1135006070465806388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018828214424) (lf 137999044542490) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 136904835801273) (lf 8560289130689348747284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120957017735308) (lf 981902375571374166) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228309039) (lf 119852807864374) (lf 4228309039) (lf 4228309039)) (node (lf 53332555735073) (lf 7674566187574735667212) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162395) (lf 7674728322658879438870) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3457383) (lf 7674674284960909033504) (lf 1597603)) (node (lf 11879653543) (lf 119858310889516) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 8191093037137563779086) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 837765197128482862) (lf 999890383050080294) (lf 774698310208405636)) (node (lf 1450033) (lf 119858445107246) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1080980466318442580) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7674566191972782178324) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657945956486) (lf 14362386518) (lf 999906875724562492) (lf 117657945956486)) (node (lf 31339772813353) (lf 126455917625396) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 138001460478012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050138345532) (lf 720658407778156566) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228079631) (lf 1135026961925505114) (lf 4228079631) (lf 4228079631)) (node (lf 1450145) (lf 1144031961552699446) (lf 1450145) (lf 1450145)) (node (lf 134156257886372) (lf 7674674273965792755724) (lf 134156257886372) (lf 134156257886372)) (node (lf 3457327) (lf 6493974574551758274586) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3424627) (lf 7674728328156437577760) (lf 1171591)) (node (lf 12550774955) (lf 9298113870836938735660) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 138553095848026) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 8560117990604973473806) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 12080701492) (lf 7969822198936891752496) (lf 5435957261)) (node (lf 11879686289) (lf 7896161322331974303790) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 1135024762163822678) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 792714902304587796) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 17046741118) (lf 7969930293024530235454) (lf 14563877015)) (node (lf 1116994424494424216) (lf 963869282746941492) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701915) (lf 990910671921840216) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089213) (lf 7010510428015306260502) (lf 2089213) (lf 2089213))) (node (node (lf 1335331) (lf 1144040758115811430) (lf 1335331) (lf 1335331)) (node (lf 14295834821) (lf 117660227125306) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642343) (lf 5534689832924518449166) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227961) (lf 7010555466210603302938) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646727) (lf 3473789) (lf 8560289137286418513952) (lf 1646727)) (node (lf 95119232770189) (lf 9298239971626505338924) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 139654889193596) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194289) (lf 8117459183229922230286) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 102263641554998) (lf 8191291214212866113584) (lf 1543675923)) (node (lf 837768498751226002) (lf 9371927869829187059758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769429) (lf 1135039055815114848) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 936830091722719252) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073868947) (lf 139647037456462) (lf 8191291226307494019142) (lf 120409073868947)) (node (lf 1126002723126591642) (lf 102259816349750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604055) (lf 5903624713299868942348) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 7674674279463350894614) (lf 3227913) (lf 3227913))) (node (node (lf 11611185315) (lf 8043564137036567134252) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 954865382027067450) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 7231799294908138962958) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260741) (lf 8560145018799807512602) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 8560036935707285307424) (lf 1204357)) (node (lf 1384489) (lf 94564442882092) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 14227767374) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 6125039686479826386958) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 94567060324396) (lf 8117360117232259432486) (lf 13624254603)) (node (lf 105015240155303) (lf 1035923578652377134) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704738771141) (lf 1144050653250650190) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007251) (lf 5903651739295679725588) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 102263641718842) (lf 7969930289725995352120) (lf 14295408787)) (node (lf 31339772796967) (lf 7822257255745224917044) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1130525562596212762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 693636810013884438) (lf 1007707) (lf 1007707))) (node (node (lf 2214813711) (lf 1117010364392734806) (lf 2214813711) (lf 2214813711)) (node (lf 12819325103) (lf 138546787237942) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600452128) (lf 7305649320498383061004) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 8191246163922941165590) (lf 3211553) (lf 3211553)))) (node (node (node (lf 172037) (lf 3342697) (lf 855771894291857440) (lf 172037)) (node (lf 12416524453) (lf 136350985551916) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434513) (lf 139652204838996) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072813) (lf 8191102044336818536462) (lf 2072813) (lf 2072813))) (node (node (lf 96216999387275) (lf 95666572099630) (lf 8191210143922015158310) (lf 96216999387275)) (node (lf 62125695672361) (lf 136351119769646) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 9298194957620464107604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 7010501419716539875348) (lf 2040053) (lf 2040053))) (node (node (lf 2214797335) (lf 1089632) (lf 999913472794427452) (lf 2214797335)) (node (lf 66524279136281) (lf 139650057355316) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 138003608223804) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093884496544902529118) (lf 7674566193072293806102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375530511) (lf 131950321729632) (lf 6375530511) (lf 6375530511)) (node (lf 13624713411) (lf 1144034160575987766) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 999876089398919180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 7231844337501482516506) (lf 3260721) (lf 3260721)))) (node (node (node (lf 139271) (lf 3375481) (lf 8117459193125526880288) (lf 139271)) (node (lf 11745452171) (lf 9371909854331165917228) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 16643981408) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 999877188910546958) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 981883683739484212) (lf 936845484885508144) (lf 9731956877)) (node (lf 16174686353) (lf 9150539919346505515054) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7969786154746709934100) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 117656804573262) (lf 8117540274411494113342) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 981883681256456244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338135) (lf 1130525567025397852) (lf 6510338135) (lf 6510338135)) (node (lf 2072825) (lf 8117315072439892623382) (lf 2072825) (lf 2072825))) (node (node (lf 12013838499) (lf 1144046255204073479) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 131953878499386) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 666610814203101198) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 8560081968405024210970) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3383707) (lf 792723698397610020) (lf 1646725)) (node (lf 792728653582860428) (lf 98967723868206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 1135023662652096590) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175145137) (lf 8191291195521168441358) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403094675) (lf 9060335670) (lf 8560262124484747264048) (lf 10403094675)) (node (lf 33538930286613) (lf 1144009971320225838) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048106303450790821912) (lf 9372081028500401651824) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164312) (lf 8191210134026410508308) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797005) (lf 1035944471454072916) (lf 8191345269503022563398) (lf 10805797005)) (node (lf 68723570860077) (lf 1144016568389681206) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967062742) (lf 8191020978444014092300) (lf 14967062742) (lf 14967062742)) (node (lf 3195149) (lf 8560117995003019984918) (lf 3195149) (lf 3195149))) (node (node (lf 12148088997) (lf 9371729710346070769708) (lf 12148088997) (lf 12148088997)) (node (lf 5973286981) (lf 963872581281824826) (lf 5973286981) (lf 5973286981)) (node (lf 16712016073) (lf 8117243010447808053262) (lf 16712016073) (lf 16712016073)) (node (lf 3440975) (lf 8560226083593100328986) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 7231916398394055458848) (lf 1204359)) (node (lf 7046766631) (lf 8043618180232095678508) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 15435874382) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 7010483402019495477262) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 94566926254124) (lf 7010591501604692099110) (lf 11476885643)) (node (lf 105015105872015) (lf 102266258800686) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206549) (lf 8486466160781729382484) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023603) (lf 8559982885914686996500) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 1116994971095728186) (lf 8191327247407931654200) (lf 117110136316053)) (node (lf 31339772698647) (lf 8855274923874838855732) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 1130525563267301412) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 7674539171474529533974) (lf 2056411) (lf 2056411))) (node (node (lf 4228128791) (lf 119855827910746) (lf 4228128791) (lf 4228128791)) (node (lf 139650796044462) (lf 116554675683382) (lf 139650796044462) (lf 139650796044462)) (node (lf 15906709701) (lf 7010510422517748121612) (lf 15906709701) (lf 15906709701)) (node (lf 3227941) (lf 8191291199919214952470) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3375473) (lf 999887084515196960) (lf 1220741)) (node (lf 15637881001) (lf 981879282807193644) (lf 15637881001) (lf 15637881001)) (node (lf 16107839688) (lf 131955757547606) (lf 16107839688) (lf 16107839688)) (node (lf 7584211047) (lf 7969786151448175050766) (lf 7584211047) (lf 7584211047))) (node (node (lf 95667109314694) (lf 98964972421172) (lf 8191291208715307974694) (lf 95667109314694)) (node (lf 11216124826914660876304) (lf 963865983540903982) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748167) (lf 9372081013107238862932) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 6494001592850987663380) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410069) (lf 16107044871) (lf 1044953867785797692) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 1135006070466002996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053766869) (lf 1130524465500487742) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457101795695841518534718) (lf 8560009908611962896406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613844508686) (lf 138547525812320) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 945866985711370435) (lf 139646433230902) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 128108608413863) (lf 7674728317161321299980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 8191075029336124031002) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335889) (lf 3473785) (lf 8117504229121800667168) (lf 335889)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 136354877866086) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788341934) (lf 7969849201842958352398) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805715085) (lf 1080962874132037639) (lf 7674701315354766327856) (lf 10805715085)) (node (lf 3959857203) (lf 8855401021365870575662) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1144034160576036954) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 7010591491709087449108) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 9060483150) (lf 8560280146579838173246) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 9371927873127721943092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 5903597691702104670220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 801734203301724323) (lf 1144050653720461432) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 127008023044291) (lf 954865381221711930) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145191) (lf 8559955861018387841038) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 8560117997202043240474) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3506559) (lf 7674674287159932289060) (lf 1384601)) (node (lf 1062944631225090188) (lf 8043591159733843034158) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 1080981565829988430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958563) (lf 8191345238716696985614) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 8926265398) (lf 936849882932019256) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9298276001523035996206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 1130507970007253012) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496542763149099064) (lf 8191246162823429537812) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832328845) (lf 1117009264746889300) (lf 8560262142076933308496) (lf 14832328845)) (node (lf 1423205656064065580) (lf 14630469686) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332690051161) (lf 6493929530858903093260) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326221) (lf 999881586957058070) (lf 3326221) (lf 3326221))) (node (node (lf 56628540137507) (lf 810742496161595436) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047159881) (lf 8855419042361449857082) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 6125012664882062114830) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 6493992592248802672672) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 8560027928508030550048) (lf 548871)) (node (lf 127005338443943) (lf 8855247897879028072492) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1080966172667281466) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 7231817309306648477710) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 94566925910060) (lf 999889283538452516) (lf 1006739467)) (node (lf 26941189316623) (lf 9371756733043346669614) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530389) (lf 1135026961187029070) (lf 119311307530389) (lf 119311307530389)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 136348368306230) (lf 8117423177522647384120) (lf 1220629)) (node (lf 828761849185206420) (lf 954862082686631988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 977398781112287384) (lf 972859989528608790) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16712016089) (lf 8560262109091584475156) (lf 16712016089) (lf 16712016089))) (node (node (lf 87971266199692) (lf 1144030862511161428) (lf 8560289170271767347292) (lf 87971266199692)) (node (lf 4228341807) (lf 16912449590) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293461) (lf 8117423158830949711894) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8560081971703559094304) (lf 1597579)) (node (lf 7046832169) (lf 11543363628) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 117661971955796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764565676202) (lf 8117288046444081840142) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 9731940491) (lf 1144008872278605868) (lf 855775192826740774) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 11677581358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9002984002601856041108) (lf 9150566961834990714964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 720657308266528788) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 1105998) (lf 936853181466918972) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245001371) (lf 1130517868027969592) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347548) (lf 6125039690877872898070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812127759) (lf 1117012562409111559) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 1035945568885194806) (lf 12416589985) (lf 12416589985)) (node (lf 134156258181284) (lf 7674638245168773726220) (lf 134156258181284) (lf 134156258181284)) (node (lf 3359023) (lf 8191345243114743496726) (lf 3359023) (lf 3359023)))) (node (node (node (lf 188423) (lf 3506545) (lf 8191210140623480274976) (lf 188423)) (node (lf 3959808043) (lf 954857685445673004) (lf 3959808043) (lf 3959808043)) (node (lf 131955422724240) (lf 126458467762266) (lf 131955422724240) (lf 131955422724240)) (node (lf 7449927759) (lf 7010591488410552565774) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 12080021509) (lf 828759092486406192) (lf 5435957263)) (node (lf 16174686383) (lf 1116988373153202222) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 9371927891819419615318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8191102047635353419796) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 16912523388) (lf 8117459209618201296958) (lf 10268893333)) (node (lf 136901614280857) (lf 9298113875234985246772) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 1130522267685158992) (lf 1826911) (lf 1826911)) (node (lf 17114718399) (lf 6494001593950499291158) (lf 17114718399) (lf 17114718399))) (node (node (lf 1297089471455625232) (lf 1117019160485757030) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 117111478853827) (lf 1144052852273938486) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108013067185733798) (lf 8191327223218675843084) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3522871) (lf 8191102050933888303130) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1187975) (lf 3391869) (lf 8560262115688654241824) (lf 1187975)) (node (lf 33538124849165) (lf 1135001672419639340) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 139654083887216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992432) (lf 7674728318260832927758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 7674728336952530599984) (lf 14027202705)) (node (lf 12148170899) (lf 8855419035764380090414) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1135033558256894048) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8191183112428646236180) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 136348502523982) (lf 8191345268403510935620) (lf 12550627467)) (node (lf 1126004372998078634) (lf 9298239976024551850036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604059) (lf 7674485122781442850828) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 8560081966206000955414) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063587) (lf 783720896786710572) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 1116994970222968890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 6789077437138304417806) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 7969849208440028119066) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 7674593220167616217120) (lf 286739)) (node (lf 1035920284480454790) (lf 837764092583657516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 9372026955618059157562) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 8117261024846317568014) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 11543085063) (lf 8191291207615796346916) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 963865983540707374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237829) (lf 138546787385422) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395718072385586) (lf 7969669061156398088212) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645083369476) (lf 139647037456438) (lf 8117450199120411656248) (lf 10182981059645083369476)) (node (lf 1098977826827436180) (lf 1144013269854765108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1130517866014703642) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 5903651740395191353366) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120956615032972) (lf 117656670437462) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216672815) (lf 6443089974) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 8191075021639542636556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408159) (lf 8191237156723686408214) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3506535) (lf 7969822190140798730272) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 11543511084) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412361) (lf 131955623329876) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 7010510423617259749390) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 11678031918) (lf 1044926379994873894) (lf 1171471)) (node (lf 62125695688749) (lf 11677728814) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 1135023662652194900) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566549) (lf 7969714097152671875092) (lf 8389566549) (lf 8389566549))) (node (node (lf 117657878806662) (lf 14362402902) (lf 936857579513495612) (lf 117657878806662)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224362949183415074970) (lf 118753900298300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852565098911132447113276) (lf 7010483406417541988374) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375563279) (lf 1144034161046044762) (lf 6375563279) (lf 6375563279)) (node (lf 104465954111648) (lf 119853210615862) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 8191183108030599725068) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 6789122479731647971354) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3473779) (lf 8560172043696106668064) (lf 1237127)) (node (lf 11611234443) (lf 8043744281021662281772) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 139652607492186) (lf 6107619411) (lf 6107619411)) (node (lf 7449731119) (lf 855761998687207438) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 98964972617780) (lf 8191183127821809025072) (lf 3288604689)) (node (lf 16174686381) (lf 8043735274921919152174) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 1144031961552781398) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 7010555462912068419604) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 17046757502) (lf 8117504245614475083838) (lf 10805780629)) (node (lf 1531963) (lf 8486466143189543338036) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 1130524467245318232) (lf 6510338139) (lf 6510338139)) (node (lf 17114800369) (lf 7231871356900223533078) (lf 17114800369) (lf 17114800369))) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 119859250413626) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454243913) (lf 5682263785514463297550) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277113) (lf 7674638252865355120666) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3506557) (lf 6789149506826970382372) (lf 1187973)) (node (lf 97318390243469) (lf 9298276000423524368428) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 1035944469373550670) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177937) (lf 8191246159524894654478) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812111379) (lf 1089590) (lf 8560226095687728234544) (lf 1812111379)) (node (lf 1482805) (lf 1035923578652721198) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 1144046255204073568) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306077753) (lf 999880487445430292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120409073868939) (lf 963886877416013908) (lf 8560226107782356140102) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 102261024309302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604047) (lf 6051198665889813790732) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 7969822184643240591382) (lf 3260681) (lf 3260681))) (node (node (lf 12148056227) (lf 783720899605282860) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 8855392020763685584954) (lf 5973286983) (lf 5973286983)) (node (lf 16712081641) (lf 7305586271203111387150) (lf 16712081641) (lf 16712081641)) (node (lf 3342661) (lf 7674737332057157451802) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 6789194540624220913696) (lf 1335429)) (node (lf 2751782949) (lf 1135001672419295276) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 14362001486) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 6493974567954688507918) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 954857687928700972) (lf 8191147093527231856678) (lf 10403045515)) (node (lf 97318524477583) (lf 1116988373153005614) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307415701) (lf 1144052852273938510) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 6493947549655459119124) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 954865384644313146) (lf 8191291218610912624696) (lf 117110136283283)) (node (lf 31339772796951) (lf 7896044232040197341236) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584816600607743361050) (lf 1130517866417356832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 7010456384819777716246) (lf 1007675) (lf 1007675))) (node (node (lf 4228128795) (lf 1135024762902249558) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 139646433083446) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738332016672) (lf 7674584201973245181964) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 8560181045397803286550) (lf 3244321) (lf 3244321)))) (node (node (node (lf 303109) (lf 3359083) (lf 936836688792485920) (lf 303109)) (node (lf 15637749925) (lf 138550008840236) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192777) (lf 119861129461846) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 7010555459613533536270) (lf 1941677) (lf 1941677))) (node (node (lf 783705509597364358) (lf 1116988374025961518) (lf 8560145025396877279270) (lf 783705509597364358)) (node (lf 62125695672337) (lf 138550143057966) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215052822) (lf 9150666041026793046100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114389) (lf 7674584206371291693076) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825410071) (lf 1106016) (lf 1044949469739221052) (lf 3825410071)) (node (lf 66524279119913) (lf 963869282075787316) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 1130517868430622782) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858199) (lf 131948912312327) (lf 6375858199) (lf 6375858199)) (node (lf 14161584323) (lf 126450683084854) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 7969849200743446724620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3408249) (lf 8191246169420499304480) (lf 204807)) (node (lf 12550758563) (lf 981879283209945132) (lf 12550758563) (lf 12550758563)) (node (lf 14698586323) (lf 16912449632) (lf 14698586323) (lf 14698586323)) (node (lf 17114718439) (lf 7231979438893234110478) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 98964972765236) (lf 990888681219260464) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 9298113871936450363438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 1035947767908532314) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 8117360107336654782484) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 119855693643854) (lf 8191327250706466537534) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 8486484157588052852788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701903) (lf 1130531064717836382) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072817) (lf 8191102048734865047574) (lf 2072817) (lf 2072817))) (node (node (lf 11476983971) (lf 1144046255808168048) (lf 11476983971) (lf 11476983971)) (node (lf 118210990497987) (lf 136351925076026) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282160193960348811304) (lf 7010429358823966933006) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440955) (lf 7010591495007622332442) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3408255) (lf 8191147092427720228900) (lf 1253521)) (node (lf 1062946280693907620) (lf 810743595673223214) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1144030862041055310) (lf 48933972254741) (lf 48933972254741)) (node (lf 16174948529) (lf 8560226076996030562318) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 116557158711350) (lf 8191345257408394657840) (lf 12013707411)) (node (lf 31339638464533) (lf 8855473078959908634670) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764553) (lf 9372081032898448162936) (lf 119311441764553) (lf 119311441764553)) (node (lf 13872496543863466164280) (lf 8560145015501272629268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832378011) (lf 1035944471588290644) (lf 8560289158177139441734) (lf 14832378011)) (node (lf 68723570810925) (lf 639030) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943790294) (lf 8559955859918876213260) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244301) (lf 855766396733718550) (lf 3244301) (lf 3244301))) (node (node (lf 12148121765) (lf 810742494550982700) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 16712016041) (lf 8191029986742780477454) (lf 16712016041) (lf 16712016041)) (node (lf 3457359) (lf 8191327230915257237530) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 7674638256163890004000) (lf 1335431)) (node (lf 3288670245) (lf 837764095133827116) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 16107044942) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 7231844330904412749838) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 94567060471852) (lf 7674674288259443916838) (lf 13624369291)) (node (lf 131403384938639) (lf 837765194645454894) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 8855401042256591503444) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056403) (lf 6051252713483388846100) (lf 2056403) (lf 2056403))) (node (node (lf 14295670933) (lf 1135009369605242938) (lf 8560262128882793775160) (lf 14295670933)) (node (lf 65424767508519) (lf 9297996781644673400884) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610379350171) (lf 1130525563401519142) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 7969687076654419230742) (lf 2056379) (lf 2056379))) (node (node (lf 6375612439) (lf 1035947770123173978) (lf 6375612439) (lf 6375612439)) (node (lf 12819308705) (lf 1080980466318344246) (lf 12819308705) (lf 12819308705)) (node (lf 15906709669) (lf 8191102043237306908684) (lf 15906709669) (lf 15906709669)) (node (lf 3309861) (lf 8560226081394077073430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3408241) (lf 1044923081459990560) (lf 1351813)) (node (lf 8560118009301034123428) (lf 94564443078700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027391120) (lf 136353804124246) (lf 14027391120) (lf 14027391120)) (node (lf 8523751535) (lf 8117360104038119899150) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 98965106638900) (lf 8560226090190170095654) (lf 1187857)) (node (lf 11879702701) (lf 981880382318821422) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 981902372954128470) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 6789149498030877360148) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 16107233392) (lf 999920069864292412) (lf 5972893717)) (node (lf 12416622761) (lf 1144013269854961716) (lf 12416622761) (lf 12416622761)) (node (lf 14832853205) (lf 999903577525436478) (lf 14832853205) (lf 14832853205)) (node (lf 17114783983) (lf 6789140491931134230550) (lf 17114783983) (lf 17114783983))) (node (node (lf 10551960982613441822734) (lf 139647037456480) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1613893) (lf 1117019159478976566) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8191237151226128269324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359031) (lf 8560009910810986151962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598033) (lf 3506553) (lf 8191291205416773091360) (lf 598033)) (node (lf 33538393350181) (lf 9298140892434703007788) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 138553901154406) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8117423154432903200782) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1116991672560844852) (lf 7969849220534656024624) (lf 11879456909)) (node (lf 3959873587) (lf 9150548926545760272430) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 9150621008329054142554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 7231952420594004721684) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 126452763508814) (lf 8560289153779092930622) (lf 6107389979)) (node (lf 105015911276715) (lf 1035926877187604532) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 6124958620587021942796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 7674638250666331865110) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 963872580610670650) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712016103) (lf 5682272792713718054926) (lf 16712016103) (lf 16712016103)) (node (lf 3195197) (lf 855768595756974106) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1646745) (lf 3539327) (lf 8191183121224739258404) (lf 1646745)) (node (lf 1062946280693858444) (lf 810743596881182766) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632852) (lf 1144031961552699470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 8560289127390813863950) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 9060483126) (lf 990893079265771576) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 9372080992216517935150) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136903762043033) (lf 1130517865612050452) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130777) (lf 7969930269934786052116) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805747853) (lf 1117009263874179079) (lf 8191345275000580702288) (lf 10805747853)) (node (lf 1564735) (lf 786486) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 7010438364923710062604) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178773) (lf 1044917583901851670) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 7896017206044386557996) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 9150566947541339553850) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 6493947546356924235790) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 6789140497428692369440) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p35752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e96985490a96153463f52d3a5a632442ae8ccea5a7157c2b18c7aa59f1c7438d92cf19ba4b466408569197d4b3e38e871b18f2331e6638551191131e62a9855718f14b366268c570a6a30ca90ad2150ee94b2e16e82df16194b2619288790f87216c3e1484d90b6213434747bb90d21eea963c6d10c8a137426d854707a21cf492c85b2a58b20b43ec52c390c61dd2071c0e301054b06055827aa57f0efc23d479b8f361daa3b7c76f021a20ec3c247fb8eda214c3fd479d90a61e7295ec2d505a6020a95dc2c1257319541535195a32a1abc2ff872689571c642a186bc8947128c34a84aaa56f14bc313846508c6093c125802ea56b1c5416f815f235e144c3eec7dd0fd2205a959c717070a208a8ded1bd10194a6636d9298900b216c402518988ae46223fcc8250ff14ac60738082a55f1fa43ee52ad857e0a8a955c2bf054d20b6422882ca46b1c5c1c2923490e71c5c16f838306a91cde43987d30e261cdc3438354a553470c43252a78cce0ab4151519785be1c5c30b86150c26465c1aa815d06fe14c434d874aa54b113c2a48510a5471c5c0af854f0a294a86434881ca53f05ac1b5529d82d6466a3f8c8750fe148e62cc9238a5371b443228734a5330494194529787aa16ca92bc80f24ad4a5606c80b8a31f102c041436d8e3e46341b6918f05d20bac92e478d90c21e3290cd21900c9463638f862504ae09648c652938f2e1f3642987cca52308dc2fc47d190321f42947c44f096920e631f87348c2320e4308528d8caa0a8a92dc71f0d460ba4175925b0a614a2e38f852b0d460dba3b0c76110cd1d9e3b388650e510dae38f8253072a0daa942c715101e4a1492b526ba4d62012944c6970d4612921b3c71f04a60e6c32d83670d3a1d2a943c4e309494a1640687350ece19ec4328726a50721d440652578e2a1454289860724ad1cee389873aa5031c7c12c816f06d949fe325873aa4fb02cc730527b824a3e22411c6d50e71203e388887310ee1d9c3b08865101e49ea3b1c7631045486e032921b067949ee28a85130bfe19fc393527981f604ba93bc63f239549d638f836aa4e7139425a527186560ab41d74509892e062a282c50500fe1422937c45908b600ba26fc125071a07fc7a644d989be1a6c26c526d8c9a1c4c36a838f0e6d49ae42d8878a4d31c4c39387af24cf1c4c36886450e6d16de2cc85b6a4cb08c411585a6906f1d9c41b8610902b1d8c40a52638e3e0db28d9c5630e26498439388650ece203443991b2a4c3158c20a864b0e2619ec33f87350886144292fc869101d497620c925b882e00ba221c443101d496691f8878a4af1a1439a52558da615a439a52538cce49464338869107d493e114822320f549368c9883ca49718fc924c7130e6d491e35d86350b4d49160ec8212a487094c15352418c6e47da3d7d22710e51d963b287aea47f216c415523d84860abc146523b8c3e184c13b523987aa16da91bd223051948d616f83548507180430786690506109a919c4330522183c2135231848e0b7c1ae522f829a04a2916c44b096548ae309922a8e6b1c4c39a522b8d76169a914c80d244f21d443247ad908a1eb2912c713048e0e24148873d24471eb4422887aa443082c32c820ea43f03cc090521d80a2082c32c91d4a4371f3c90cc83b0edd0c461d983e0860f0c1c34b8310852b014411682950415485e3c0921590c61e52909c45d0a5503de07c80f70d494846171836688831004220520f8d3a1a8c26b520d89761304352520ba416405c1149026a41708941139032a413482483383fb20b548261fe83f920c1481e01e8151010548162df8626a40707440fc92018d860c2a8fdc05323f547fe1ba8358a3fb47dc313871d02e147e68fc904f07e64182825d04b07da0fac826504ba0a20fcc82551fb87720f7a8fcc3fb07ee41328fbc71f049a189a8fac159082247ba8f0c24923c147ce10c8227202947c611382231ff947be028822f010547b61128338a3d705e475351e98a4e189a8f3c8630f61479626784cb0d49478e3398446a3c3196415251df80a6101404151dd8e361b8c35251db82e60c3a8ecc3a10752406a8ebc40f0e1219cc2fc479b90c61e6a8e9c05123a54756115805103a2083a8e9c20f002e020a8e8c7110fa61f6c3b3876310ca205428985150cfe17fc39741bd870e02cc0de51cf849a09f40be836ca39b0d241a58082a3971c4c36a83910e7947262078082a38f213442d87d6a38b117438e8531082e0f828e1c8750fa5470638982df0daa0d748d48736a37f46b42c851bd90ea206a221c76110ed10f621e807b0885462e8c58530a3371c7c8cd51bb8c7209ea8dcc2e3061d46de2728590a36b047c0c551b38e26192c20a87350d0a14428d8c343061546be0af835ca35b464c40d51ab824a06ea8d2c6b10c5e0ddc39447d58e2646aa1acc713234a1d9c43283590faa1d8443b91ab8e721cec33d85fb0e510d661ab868106b146a643b91a790d21f528d2c7130fa621cc1ab86870e71468e16e835486b30d643008728a3431c7c1b3519f881617e28cec713101a203c3b3876110ca21dc39385fb0e69466e126836aa333057c12385130d1a0d728cbc2df06b5465638a844d0a7214428c9c87510e546461a1811f06151af635e8730a31f14bc351836ca31b14bc8c5c46308ca00ba8c4c53d0a51) (ReplayFast.packedGroup 6 0x17029bbc5df24c94dd640a8512a6cf09340b59262a4cb17042e386130cb249949b3820aa6e7172c27186f4a6e3115c250536f8f5e1ca29b6c6590b814dae0ea81f8a6d305ac1b6536783a2169a9b2c2dd06e64d729b1c3b307bd4d8698c886ea6bf064c25a535d8e524aa41ab468f900e1a3a9adc6570dc6100c20885c0a6b3115425040b584aa02d41535357825213729aac23104154d4e4378726a6a30764105534fa4be1442032c3c30fce01929a6d1a30dea4d2e4008854a6931d844015347909621da994c63526514d1604b80b6a6871d8442b534181f64cfe0a58128a67b0934931533b847a17e299cc61f24e920be354853709da465442b86f88ff310542278829105e497c3fc88070a3210ac0d384b8a66f0a9c1548251041d1ede3db876aa2b3419c7d2819d22b14cd616e8356a667025c05e42bb8ed61edc15d533183ee0c22997c25323414cb60ce8592a32b497c3b09194a6571b042d253298d761692993c09725294c9604b80b8a6470b141618082a643115c294531f89da14d42c8531d832a165298dc4bf0a154c663b18590a36f14ec8db5315889a4c2620a8510a5db0b341648082a5cf11ec3f78810a5c303ec09452c78d5613b437a52b78ed61edc15e52b589b2135c2308128a54b13a437a5297848e0d7291ec23b0bf148c640284b2a44f036405d475f87660f8a3aec75d0ebd489627386f4a4471c4c963520380664b828f5c71d256d0a0e3278282a39f1c7c8e75199870e46628ecc04d262947161c192b4a32b1c448ca518b8e3a462a8e0c03f240546be1c69222a3471b5c94b51498c9a489243ac053238921a638b91ae90c70e148e048618b324c2242dc71d2291216638b91a290a7166443448518c664b9a427c63325d9038e11c80e290931c4c91348458e2a4a92421c643247920ee1c0923090471c4c411482782ea47aa412c3ab23b1042e01a810a8b6716642d941e3806e078a0f0c03703c10f0601c83c0878700e41e140a180660282051c0330145029601980a4824f011c09342038092080a100c0490401044601a8110878b00e41e2420580920812087c035021d043601a810c8e731c4c39c45b58b3216d23b8c8750ee1200643a88268fdb21d440047bf90ea1efa3f5c83b0fd91de641d87788f6b20ec3da401190a600423f4c8530fd51e8e42987a28f07214c3c147c78fd21f1a3c9c7e90f25201e41288068f2320943c84611908a184241ac84510851ffe42d88588f7b216c3de47ef90b61ffa3f3c7e70fdd20ce3f388349033206441947e590321f923dbc8190f6d1e7e40c879e8fbf218c3ef475d90c21d723d0c8610f411a3e428868e8ee7213c347477190921a3a032c77300c91dae3b880648ed31dac032475f8ed20192008c75f002149fe389927e86ab1c5c1aa435d8e2e0d721abc71706ad0d6e38b835a8e4f1c44393472f8e221cba396c7110e591cf6389873c8a2b1c5428a45198e2a1462288c7150a21144e38a85128a2f1c5428b530580a64c12981c04d260548be027922ea52b013494a52bb84924aea922c05124894876115921ca443014491046bd8e321af290fc03d243d0c460298310a4f3013c93c52558c964952909c71d2425484638f9210a3af08f48eb420b80a2082a106c0510419083e028820e8427014410943e380a60f8a1f3c05307cd0f8602983e087bf014c1ef43e580a60f923a5c71b0e95084602882108a5b1c74296452b8e3a14aa1b7c71f06dd14c638e85308a531c74294452f8e3a14ba8c4c71d231102f602680bc8257013c095412f809e04ba096c04f025902ee02680ba816f013405b40b9809a02e2056c03b0159048601e81208253013c09441f9807e07e21e7c041079d0da638f8368a34b1c448d247318e321cc2983c04d260d4bfe38892fea5bf18c496f475d8eba004298bc0cf01a640b298ac0b701324c4e04d8626a623019408587810ed54c3e12c82570d4a4c3622f8461005d4c2e0c8818b012202b2984c6450b694c1e06d9302a60b0ee41f05303813602e2980c04d00a20a9297fc7150e2e3002911c64d0ade02cc8e5922305214bf602984d8a5e74bd497952fb849a05d413d52f989f2136297bc455094d4bd62ab854d190d4bce647856319b54bc620184090779452635b84570d493ed68028eb105ee40c277ecf011bb6107c77e4f319cc2454420f91489c3f387c79881a71f694bbe7dd8f39034e389a3b3c7110ecd4a862cc86490db24bba433d2a110cd4bbe0ff85b48e6f1c4439b47298e221ca2976c2cf049a09e23d2c8450f491cae388872aa347091c8d15227889e157c28947378e52489c39b47f7908a1fda3e9c55f0e691d9e3b387d2897b12f435252eb85da1a92974c717048e0e041aa52e7859e09fa971c03d007e4b8a972c03d007e46e2971c343060d471e8e3868e8f4f21d43d352d7a5ae0192970c06525ae0292415c6510b8520364068875103616423fac82b10b61fd296fc6b50bde16928f3c4f909ad21a632285b28edb214c3b680648ff71fec032479b80ca1e6c0f0478b90c21e2a0aac71d0e36479a071c15501c5212e434884b0d1d46ce29b91b28edf1dbc032480990121e064318780a3cf15cc96f47758eea479c15e52dfa59e351296ec373143d4b6e506837314494b6603280a125af4b0c3b547978f2e071a96ac5370a7230aa967c71b259e)) (q (ReplayFast.packedGroup 6 0x523a080c1010d490186076810c80bf018402f806303c21e7c3c3877b02160024050400f80c2017c005800f293d529e263812aa94b1c341a654a38f3a52863bb80a0a93f0284a36810ca93b177422341e380c2018c0f181110f3e1e1aa4dc6370c4e09b42d3549985ce00baa4bc08f01aa02e2a4ad249292746a41aa5253a4a61c9aa48c5370a9a4fea8c7c041231d523e04780aca91b14ec29c8cd6a917117426d54898ffe1bdaa43c55f2731521689d91310b0e40e2a41c6c524de129aa40c5fb249151fe3b888548d0f1a1c1aa547d818a030c80f544b81a2031c70b420584320812a0ec5fb0e4d4f9e31786af0e514dde9a1872aa39f4c3426d48538da2499c92c885299d71a7435184da8ebf0ffc3af4cd38ffe21e235cc6b918a51f7636a942e8d7333ac29f85410a36147c3ee853306d62e0c3ad947f0e260e4436a945b10f221dc3e1876126ee334c35c941d239e50bc16d85fd185e51f461e46b985de1ae48e786df0d021abc62d8ad324fa327a9bbcceb0a3e2e0ca3f945b10ee1d8443d87f70daa0e442a087dd0eb60dac29f851b0a3a14cca3d8c65283a50bc9f3944b0bf617fc60f933d01661a5c920842b0cba0f449bb547f8fba319aa3ec44b1095334e36a8cb915f6334ca2a812510f2201493951cf8a66473c393547b8dc21ae28d7c1ff235d51e6317872c8d731c7c17186b90d4951de20f84b8a8eb0f44214539d829204b2675c7dd0af132de0d38e1c8fbb1d343ee4a4986de0bac09747dd8fba15c428f85330a7e1d2463293ff23360d3ca25886b10de20143b18ceb149230f43a88505196e4f845c194751f0a065c78f4ceb999632b43a8939d19d529262c98c3d09ca29229cec6cd0896504c5c14a498ea2292465b939ca8eb049461e54738d521caaa25d41d289551c62259412a8df13942c9546d8ef21e1227ad21909e9202e364873889eb202c27a4cd1996e327c2768cd0996f13a42728cb6a8d703ec09554698d0a181c288546785b60c92a32c24327d1518e39d87390bf619ec3935461824a0c92a2fc6c9285d517636286a4a8a7205c40a92af10fa514aa2dc3911045516616d884ca8af183c1ae545587261ce2a29c38b0e761ce4304868706b951461c9944ca89f0dcc42c544d8c9a1ceaa25d3df0e4d5126365884ca88f0e1c1238868a88b0e1c1238817255e21a2a21c24904f5510612482a6a87f0ab40e083aea87b0324052543b82be0d6aa1cc44d0a2550de32d839b0e9550d60fb830ea39f2cbc17186290c5e28cc0fb91cea8670b8c9879210a787047c9e154318cae172294cc4430a2949f60ff92988f9b1ecc3e6833c95cf2b9c1c6927d0e961b9466093e124f549f61b38ae70c3e49d4999927d19054cc63619330a85f1c9c3d78738a85b4c3c93151918d6e0b8c8c8542b8dce1a92a14c6c30b49509e35a9376a84b182c28854038d6218bca0154238b964a829d9c65b276550863178726a83f1914a0088792395507635886af1689506e3268af6a7e30e549f853d5a7aa1452a0cc2db0d625002a0bc64b239550560fb8306a827049427384b4a33b467492b5411828e04a2a07c2e324c51f763ee8578a81b07dc2d3540b8daa204440a884d10fa180c8e553df8c5e28ca524d3df17de1c9c8cd862f1491502692c92a0a80f1b549c554058522069c194540386ee1cbaa00c5990db221329ffc2e306d14ff61c18c0ea7f7203c39c47dd97061f7462453f98d8a047c25347dd8fba31929fbc25924e91f763a8853327ee314c63186a90fba21948e1928327ea2f523eec7270fba2f529fbc7510a664fdc63186a927ce219494193d50a2a05741b58ab2a7cf14cc3938ab30c5218bc129836b146605f49f353f78ea21d2463187150a664fdc436886525064f5428a851102ba1a248cd92750482307c3278a330c5e18429fbc6a9071a0a042998727183e18a431780b3146609348cd921102fa4ccc597827b06620ea472353f587060b7c9f9c15f06ba183c95147dd8bfe18041c182df02be0d743ee92a2a7e3094c90853ef824a3e129f6c24506ea21ca9f5c7ff0df14fa6059864f051d4f9e15f827aa7cb17f439353e38fc21e0c08553e1825e49e407e8368a7bf1aa43578cb6a7bb0b7c94c53db810201f4286482f8d9e20ba9ecc31d0df14f5e09286db24e7112c93953d5882a307a8d8c6b923614f4e312827aa7a3049436d928ea79f1054059864f084d4f360a6812c95430e341c18aa0a79708bc108518986c6189a29ed1890a7a185c35e53c98d8a047c25253c78d8212929e2c45509494f0e362830aa783095c8d053bf823e06429dec077088d4eee171830aa7731b943a55339a6721d2a9dbcfa3033639e29dac14902514ece1cc874aa7631e043b453af83ee4eb631b85aca7570e5c9c953a98bfe1c9a9d3c6390e614e968d68592a74712a40ab84090a154e8612691a0a73f0b8c352539d90ce164a9cdc7ef0ffe213423f82f10df11fee1fd822908771fec21d53998d921aa49c1539790ee1d843935395813202f29c9c24d24214e4612b938f84b249ba9c6c1eb04ed4e2e226937aa6ef1b7c9bb5389903a164a9c3c3b7079d4e161ca932ea707467428885ff0c0e1c9c3d78734a6f71abc29c9195233a144443b937aa70349ac25a481d903a206c3b0919326ff1c9c2fd8734a6fb464c288937b8c0e1cd29bcc5cb07a2) (q (ReplayFast.packedGroup 6 0x581e06d9324ac0b18cc33c47e980721fa43b680070785017e06c9344801f003c02f5215a42a071a284c48f0a111e6615e87b50f31580e37084e0ac03038405640e78476039aaffc09f013a189a2ecc6c10bb157f60d18de8abf70b9401755f9a31605b4017539f8e3e4e7aafbc0d923b157d69288668a96710041f042a980f652ca150c2a90c3e0a82af9c643051d555e32d865715851cc631a95568d7f484435f86190e6157c643f873aabdf14b4297845d0af557b632d839904a60eb415355eb85c646c28d5c56d235557a635a83b30d4a0ba401755e7907246b42cb55e581ae4c92af1c45d0ae214a28d5d45b23561e4443e52b9858e4ae2af0c3ad0cf14d3636b84e72699577e31594e0abbb1aa4a8d55db848e218aaecce7922f6107c8b855658ca219e2030c13300c1176631885a6820755942ec410182060402aebc0870182028aaeac3f72431574e2018082aba3101caad55cf8cbe10f2ae0c02b2b8157363a48578ab971c0c37f94d6a5af022406692d72b5d572606d80b8ab8f102c1e755c58f0e09fe3e8833c84eb09d430c827eab87104428655c1898e0f7aa41c023003a00540149482ab7f00a410545bb8b76083432a85f8a94b0564a5255bd8b7a083aaddc5bd080a0f82adcc4110a1556deaa481f8ab6b10141ef55b387660ffc1e755b18812141aad7c0cd014556b629f95ab88ae14baad4c0d70171569e20183deab4b1e540e355a381e604aaad0c23723bd567e22b852aab3b103428554ab809652aa004c0cb0011558e00a801d01051f2e0ea82ec8677004c00d8082860b0c1418086a4801304f4112826305ea0ceca6887cb0012558aacdc13d05ea47b4a66d4cd0221566603b807b0a1611542865547881a551a8f1c40f23c5565e04980950c4d56462619590aa7f08aca9f559580f202040568027079d1dbe01a876eab2700d409f83f90edd56460a6946aab1f1154270558d8076037404152d5881a111a966d2d5259a311429d8c28a5ab4b54966558b81c20254056558980ee01fc21f4809880a16f4982476b8ed61f4419c44f3821a2024279558781f648baac2c23d046a169a9b1c45509f21adc25351c987fe4d8a073c0e72391560e14b820d004a02daac0c54103192036226880caaff0334052557d85ea04f4085557b881a52d2ab8c0d52ae155e601f803b04f955de90c86f30f9e0cf2abac0c9011202823cdc153092614320e7c1cf0f3555ce3b48781022155c604780b6aadf18443ec835aaadb030490c556b819e4adaab4c60f0a2d559e2a4844f0a25559640c876aaac74b0c0505561880e52c2aafc20f054555763db82b8aab7038421f4c7b8ade31ea968c73325a64b42aacc22d0419555e35d8730aaab05a40b2802eaaa718fc3649248a81b1b0ca0655518abe15345fa4bf397e6154c5fd554f8c261864153554d83b20bb2aa5d53f2a9318dc2d254a7829a529aaa3c0e5087d1356a6b8128899b133426a86a4aa8b01f40945543a9ae04baaa0c22f041d487e0a3921eaa7f07440fc553d8d3a1a5c2d283b324c94f0617493c0aa7717249aa85c0aa7316b411b85a4aa6f10cc553416f82de4fdaa9acdb5210e098486c55338e021c1435255318cee0ebaa6fc4ed0d92537c2c9552f81ae4d12a96c56f0ab62b0292dc6a324b554ae312825704b2462aa94d3eb10f14dee226856326f5549e36a9248a9c7538c42a55258dce50caa91c5330e4d5486373945d88aa5172a8fc8550df15476369844f2a31546e9b78734aa3314dc9c152c985b64b228d1c5992345545e0a4812a8a4b1a8c28d8525231a0dba98fc72724524c22406c80d261146f68de931eaa2b1b3429b84e92a271c9c9a186f4a63b10cc20a86410c5614dc393886d10ca21bc3fb92830ec6109c98e8514aa2320543159352aa1f15c43a5534d8c8216642e6934caa1b052c096480190022192a85c0770251496e298841924b5542622e84d68fa71b4c3e955078a4a0db23cbc76d0f2d541631b827aa933092c1279498aa074abc43f92488f63032c15c80a125861ec2a80d2490c120d52236c7bd0ffe213417e846d0df153fe9c383cf0766135aa7ec2db0ee153ee0af8512a9f3207c2c854f7848a0d52a7ac5cb055a199aa79c1d104154e3e35194d3271e498a8d5c391235553c60fb863704ed5226a448878a9df115428554eda3264922a75c2e702260c2aa74c11925d9539e22b853f2791539634d870ea9c7464c39a54e18d620dcc39454dfa35a1cd2a06c637281950ce38f9432a9bb14eca6dc6af0e4d1f1e95081ff10621f1c19453518bda4d442e454d9a9b2536c52285371499536e29a853b14bd53665238a570a72299aa6bc0ff01fa1a92a6ac6590545534e174825724c5534608594cf867253363e88786a9970fac1d8810d0f120f0aa64c025015a1b040f694c78c6e169aa62c001014516e62dc83e0a9870324019804701da1dba181c3030241530636185aca97f11dc1d883c2a97b012c0238f948fcf195c3a5477d8fce1df2a5dc5f9297301f428554b789061a92a5ac0e7088d52ce03b850aa963038422254af880a0f92a56c6910d3612923c4c7e70f112b660ab850a957b2af42a48551157d2af656c854b15791c3638685f8a4a718ac92954ab87e21db2a54c6170c4a09daa4fc33f075d523e35f87308f3f121424a86a48ee720b43b9477b81aa) (ReplayFast.packedGroup 6 0x15bc2b38c80ae5b33742b28c90ac33192c5604859ac322162b95c56714ad5ca69798cf0ae4f2fec6048c0b0d925c962b3938aac5b1954b16572388121432b90c69509c15c7e2e68b5eae3b05ac9ff564b97ea2f8cb258c04ae37177433c56df97f65b7c5f1425588c6119412a8626ae33139c9f7571785c65c3ab8ace5f1f0e066c82257138d861b949cf5711acba54ea8dec4330a9646f4b83570f87364cbaa7ec6cf29f95c1e29a9706ae1b195c2e0547f8d9a51fc912570b8a8e1f9ab36c6350b59571e020803f0b5950b6b3695c6a73f4e7c171845f285a571c0b381ef26195c2637284d6ae0f152c98a52bf8d561fbc3ff86fd0df2172c34292bf0b495c1613a8185060d5c0e5e88535179d5c06379903e82a3054409054498b325122b7fc4e72dfb4894b7dd6eb08f55be62e58678899b014c98684cd02095bde352925d85ca4972b7ad5fb0d4917d62fa83cead7b1abc388844b2d795bce331915eade300ec01e8188addf14e4a1c565b8a72596aa3bc1250db651dc0df54e58d2a5392b76c3fb0ed9518636d9460add7172c1df85a4add31b7c2e056e78d2e1a7438756e58c9e1842b71c4e722a95b8602880530b915a0631e9680adbf14e4b6c56dd81020832b6dd6d710d61caab6cc56526295abe22696aeadaf1b3c16d846cadab1b0c9cf56d382d658da66fca5d19be210e0ff88428b6b18f42e686cb0b695b4699282a6ad9f18dc2d456cda81a29f2b65c0ef02155b262e686cb0ded5af62cc96bca5d700ac01692ea84ab0954128802ead8f106420b95fb005e07ac18456c5820e11fab61c45d0d4948963559224accb1aacb3256b78d565ada912c6cd24495b063eb85172d7f182c42656bd8dae2132b5dc12309c15ae69d79677049656cca9d56b78b321b2cb2756b58cae1b8c2e156b381ea0482b58d3250555443638b8811102e2134957860d06b911b6355846c9dcb10241e747f987aa1fe48d14473a21a11cc77256af882a145ab56d06d1c5606d479e56ab8c2e189413e56a9849259de31b93af2cee5a7ab53c03f007609d2b52c1fb0b85571ea6095c70b4d5a8e0d18e36ad430edcae3569fa75e571ca06569d805605c2b4dc10102e150d63619434ad3309d40bc8306a8b31b3ca2c5697ab6616a2b4ac6e710555a4e05985651c955a4606f80ac8f534fa4b42925f0f51389679b81b51c495a3e70d8f2d036a40f2b46c3b508354436772847508f24432b45ce271e7206d483455fdad1257f47be5689833e066c72a4edfac3e5a22239cedf08e63b8ab44d0311e5606d470c561fac3e3dcc0d18de6ad0f3a0c75881b51ba15a162268565082a1462b41c1a31bc959460ff9650ad031734333567f873659f61299274aa5754ac92d9262acf71b8426d5679864a1efe3df8854acef0ed431356758c86199ab39c5df2ce31b7c2e1566f8322037c9854f7b9ca640ec0cd8f7aacdb07bc017566bac8e594c1e756698d6a177ca139667ab6616aab32c6cd09ce1be2b31c5cb2cc3077c2d3565f82a60482b2ec05307ba00ba887d32505413b9688d8ee508ee443ab2dc44d0a2d5966ad985a5080a48aa945d28b0c4a14b294ac2a3252a0aaab2bd20f245e1382b2ac5f90b4d48aea9c85f90b4916eea9f85bb2455594eb238081081607e42d356518d9618f42e685b526961bdab27c715089a212ab26c5a7233e16b2b25c6ab26995926a95925b06dd591e2d6953903f14d3e3e9844f0abe4d3c43b538d84964e32b22c659054653d42e156438b96199ab20d50d025a051c1854ba18d921b545d0525d8d460b9c92e8530ac7f58f4aaa852b0a5a119420c802eac7b118c20b8528ac7700bc0299620ac7300b41dd9620ac6f0b8c99e5635882e1064aaa802f0226062ab19c307295209d40bc852e90e71ca49548872ac6318cc1268276ac5f5224aa9556f8e2e55bab0bd36f10ca1824b0b562d849218cc313562ba34a1ebca285629871e58746699552a6df4dbc924544fa9c24aa4a2754f785ba0dc4a7b561d86621b3c37b542d8e3e50b28c4c71f2311488e2cc9222a72f18ac9cb55dd8c565872a68c13d29a14d4634e9350a93b101ca4e47f98aca1fe2a09c6db2825502e389940aa83f1c4ca0f530f8e3e4c3a8ccc7172331540e36a9502aaa31b24aee4bf3aaa22fcaa61c135298552ee20894ba8f8f1b643e3531d8ab24c72a83c51b2a0d51c636d9470a38308ac8e0562385be588ab10c6572c41549e31f9526893f052c24f45bb846216eaac1c0d92b0552fe1f794be8e1b08f438646b98a8e1ae2b13c55b28b5465629c9194ab3b055cace5483822e520aad1c1472b45529611e94a4ab7b08c4ade430382a20c0a2dcc4050b71468e32391a2a8fb031ca3e544b81a6512a9efc62b27bd505e2b7941690c31b44430483b8e2e20eaa79c22b29e51f9e37187e6a75f1b0c9d7562588024c1290ec1d124390c461ff8310aa070e14a819234ac4709141c28354ac431b8ca9d561f8336067c7255397a72e549aafdc2e72bf558769b7952689e704fc279561b8582510a9e7c565279d586695788710e55585e8e18354ac2b15043985613ab661702a4ac5fb0c025252b08c0b30c9e0e4c2b7873d10f61eb43fb82910c1e10aab07c23303f1583636085aa893f0d34370812a891b123424f86a4ac171b9c2e35429a85207e2b04c6b50b4d4c4e12a829f2625)))) (q (q (ReplayFast.packedGroup 6 0x5a14647416d85d605b41b44ce98dd611a428292792e323332664c5dd0ca218c4a9d882b29e65a5a56dc50d09b912ce375835308d2551428284b319ba32fc27393ef16aa0cc4b3288552326495464044b38dd61d6c318835308d25c740b5919b24ea0da41b5861f0d2e0b6434e86a32e76584c29984b319e22d945348ccf19d25d748d244b38d2e0b641a9919b0dd611a428286cf0e262cac1988adb071e5ccc66484b295b72b6c577844b0b325bf29f7ccbf27e24ffc5719279071e4fba259ca2f10f25b5c259837719995516aa28c44ae670e3cb9955458dd61d6c318835327821b3c22e971d02d65cec8cd927506d20dac29986250d2e1a7417585310a8e551462c96190e69551623496472b66117435588790ffe2cac198961d257e172c27185a709ba55140fc5631859e58c2b9dc16b2e8649d2b7ec4e70d565bf2ab4c2bf2ad15c9e1989650ad731694ad9926486a75ae41a9874d18b15ae65bf8bd12d725c2e62286c90d565e0ab5ec2492c2d50ae22e942aad7358541a9564b870a0b7c294852f0a8e0574bc48738a9f70914a815449848a0dc4a8145b58b9a1b3c91f87ff0b6a0c6437b52ffa62a2f8a400c56d28e10d4e1a98d0710014b164358865109a4a0ca124d0787062dfa602c5992589200697f875306a6302497f880117f62dbc367871129f65122400c71b16de1b3c38886ab0dd611a4400850517ea112c2738753180e592c3f386e30a8e0494a0988030fda2154b32833106262c6c4258d070d86550a400d73f2a1e5dac3a98a9f0cae14cc6038c050c5617343938801254151fe1c88b6ea5ff302c5b7839106a54b162e6947ea5771734912c83b258a4a828d7c7112ef50d4e1a98bd09a730ddc9b74a63848646ba235c46b1099216631f939686a70d4c62b44b38d565e2a1a9c6eb06a612cc3ad922516fe21649f386cf0e2e1aac2348a630a0a316461c844b09ce34e4426887924aa306a531c6510e3a1b9c51792bb18b249c4b5c8b2a90b34f9c51792bb18b2314460d8aaf048e46ba259cb7f244a1d4c62b86ab25fe21643f386570dc6151c2b88a630c561c9c43584b31871298e37584690a0a1c5c3478cca90b34f9c97f8a630e2e1aac42c8cc918a2314c2e6947f187155a612494f090b31174b9f950f0ae25dac309861f0c3a18ec298817702fa09f40fb885894c71aac532862b0e4e21b4435882d2d7a298c3f385470ae255a2b5ec5cd2d7a4a84528973f13dd4bfe38b86eb08d214ccbb5850525fe1f9c2a3868f187155a637584690a0a1c5c3478a50a5ff14ccbb5934ca44b0b7c5bf4cc98dd611a428285991a72139c6644d3baad20d721a9c353244a4bfc62297270d9e1aac69d978319e15b7e959973510f2180c4264d3b889a1aac23485391a765df462c52ff85be5c9a912c35325fe1d4ca7d8c450ea64892a24c44d0d56302460385390c561c9c4358865109a5124941860b180a5c2c28852258d9e489462b844d0d5611a4629862b0e4e21ac69d884cad5f34acb9d4d3b8a8a34ea9f3c24506ea4f9c9548354a9f71aac16f8c0917f6301c5d7c5390c565b7c3934353a5fe2eec5d78b6f06a62ef4364937b171d0d4e22685390d561d4c5dc862b0e4e21ac432928329f62edc1a99448a9f711343f3854729f50d4e5c7868b2506105432096af06a620dabc5c44b09ce34e44265789a3520d72bc3d58709c15e16304835caf07159cbbf578183fe16d2bbfc38305be1c5c226815f2ef214648e3c60f0c16471c434577d8e22212c426887710d65202bbdd1a529fb53f4432468f85be139c22586cf0d560e0ca098d390d1d5de61c182df02be4432bbbc6c910715cd638a873510f25cd443b547f8d56112ca3f56ff88965bfab75c7ff0fde1aac24096eb0de95bf63b887fd10aa5bf2bbac39324915dce1c594f6a6bf15b49af5771855e199abb7c60d10d15db642688110a215daea87861d2bc55b960d18e4ead7f1054b7254538e26336c979844d02be514c39c85192d7e21e2918d23110f15da630f827aaecf18c42d255518c9618bcaa85481a9021c9abb2c169083214c2bb1c64b0ade1cd2ba7c63304f5585e15f827b292e510295dc2cf0c664aec124974ea733159c9cc45b78c8a16da9d4d25f0ec24ea4b2d527187160dcc16e94952c2e5382912c469259912ce36684e7089620143ff84b326f2489242cd7630c561c9cbb1862b10da21ac41a87ff24e22cac42c8aeeaec72d845788859870e2162938c5cd2d9249c433353e786ea4f9a42cc37310b15d862ba87e6a45348a4b77575f81de5342baed6bd10d5434e1c390d2adb318ac355872710d621943ff92832d92335cb6c8c8aaeb7062c0c8809102e159560fc96532ca9560e1169582adbf219494196deaeb30e1ca27575782e2061abaac6570c4d4d363558c3918a6306c9a68c50aea70754352575190f2208aba7d49704f555e63128417083255e4017574d8dca1a92ba5c24510e55d26020803d08e550b6ae3942cae8f151ca17574588ba15c429857438c4a14baba0c03f007a0c3ab9fc65b2a1f1b94a87573da0363d740cd8e36ae775b5c43557398ca2584e2ee96130b495cde0af856728a6144a98ac56326295cd6426925f28495cce326924884ab09542974c7b8ada31eab0cc64d2c315cc631f862b26dd53b6a768864ae5f110c98456b7a4ce5adc43b572dae5a) (ReplayFast.packedGroup 6 0x33241a9837f0d9e2abc629955310f22014326844d0d5611a449b89350ace200439886bb0c6a30e435f8533273e5cd416d8b2a86db27bc414835308d231142a083a506d933263ab89ef86a620a41cb8c5913de1b3cb928c5693df0d4c414839706fe1aac23489ef1992336c9668cdd10b23362664c35310520e5c62c882906a60dfc3558c5718a633242998858999324dc49a936893df20a41a98395072e0e841d183a5188a3164234836d0a6605aca6986cf06a60dfc35593a913de0cc462b8469291a112c557973310f21f0c19181ff1872332462849ef82d61c7c36786ab19d227bc5798b6305c658dc3618c8f14ce50ac5318ce699d314cc557973310ee1d84595942128a628ba1b6c16b2de20db4674818d0036019cb1b80aca7531b3c35582d925024d9c9d4853318ae2abcb9988770ec250845174ce982d65bc40c5836d003a33a29d4c16b2de206341b68067015934ee16f871502be5de4b608d3aa5ff03f40974baf975e0d52954c37527da2ebe954872e90534bfc3a68829175e1b3c35593a92efe159464753a990521134a768baf05be1c5c1a986cf06fe1aac29c8c530c561c9c4358865109a470cbb74829905231125d7d2ff105253b460393a917f61aac5d754ed8ea64bfaa2cc53929194bfe97f8c58a8a707dcb8252ff90525c2ca29882906a60dfc6058c0717f65c0caa9887724be4bfaa29d459105253b43ab82df0d9e0d4c1bf86ab28a633c2a76c75718115236bbe85fd0c0653b43935459905231643678c452e5a4e2aa05d6792cc94aae30e82a493df33341a9837f13de502a414c82925561d3462b53a98e9a3022955d2ab2751502e4008ccca7531bacb0a875aa55720a43ab8c56a31720044f7c56d100a5d42414c9ef06a61bac234882925560e645e88c530c56462c9abd40d03ee5a7c9d7840b005a118c1d99621267648f49a6d7052c65462e59587110d560cc41b994e110e621ac30696d69a7f1174a06969f275e102c00c8021005a105c69f918aa55727bc39092718dd61d6a929c56f191946be31f95dc9a63195c37196a493df1d4c4f78bd118b21b3c3559271165533b650f91a5163532fe36196fc93df27bc3a98c5893df0d4c399839d0caa1c7423496a910530d4c1bf8bd1145e0b7c9f347a9acba1722259c54126d10d4e5bf83530f524e4c259874d10522d8c19893a10d3a1d4c67686ab13de1f9ca1b8ce72ca22bca578c65b255520a641484b306a61ea49d0869d0ea61a5c9c9919b0dd611a44f787e7286e1d2c309863b266632fc69892fb087a0ebc19596d92cb233645788c8d071a15947984d31997e1aac15683a91a625b6492983312e3d34c666c8b6115e23234198969296bf18ac39349ef86a61ea49c984b327421a743a9882913de1d349e082eb2336059c5af86a30d2e1bac23485750c6e5964698968d0e8a4902698d22b0b4a01fc20893569a57101c2224ce980d2048265fc6ab0a7252345aa8ae32e4e33625afc6572c4215d437584692e2212fc039807111ae0d3419885452e9127be1a987a90966093432d86372c2d20a61a9929d0f5312cc3a68c5706a620a43d492750c3e12cc1b4869d0e96151c16c874d19d211a4966940b0d9e1aac38893df0e4e27bc22692c493df4d34414c35309661d346748469259a1514a058cbf06ce0dac2a3815d18ae1aac38893df0e4e21ac43292832dde2d5452b83311a620ddc34496d68f5333a4a0584b30e9a05744148a6715e6336c67682af04860e343d48c8e90530574a058cbf09661aac388934d089a14e49d4882913de34ac315872710d6219494196ef2cb6151c30587e728b25e045af4d2b96c229948d78377071a34aa4f7c44d0d5629fc4f791a5235e219430592832cb54d363888ce9197e2d5452b8ae3066246941bb838d2d5d33a6a058cbf06a64f04259816b06d649d41b486190c3e1a5ca879647239258849a64cbf86a612cc3a686ab08d24fc417192112e3a4ffc30c815d0d865d04a0592cd197e2abc67493df0e4e219494196ef126e5c4c2b08c38997f0d4c259874d2e3a11a4966854527e21bac4ce8ae32e26141465f4ce986a60b8cba084b30e9a26f467486e5286533a6259874d071a33a2a05c753096532fe65f838d2dc512ce2598c58a80701dc16b4d3fab665e1ca7f4cd7a4be113428b860b2c9d1afe3678aaf18a630e4b9986e710f6314441697808967335c35f84b30e6214cca0183530d5634fc1b482d9089a1b3c3558aaf0c9a159cb9a4d3f889a057459582db1a7d500e2598cd70e6214cc1a9844d0d560dac9c2815d05b234fe2b3940a99af1afc1a984b30d9e1aac2348d3f0e6215045aa8cd90662500c57197332c52594443c85cb19ae1ffc35d86352d7259943738cbea80726744cd93c10d9e0dac9c2816702c600bc1c8962f0b96173431a953d19ad34fe3ab84b28d7f0d4c25986cf2e3a4fc435f93ff0a660574622844d155e5ccc43b925f0ace144a698c377280634c4a7e4cc98dce3322259cc590dd61d6c25986cf2e4a584caa284b3089a1c5428786cf0d562d8c579833105b60e3cb9996b710f2339c3e187ff109a19442ee97290646599469f81fb199a170c267960aac270d4c9c282d906d60574259844d0a1e1b3c3558469259a5c94979940ba816144aaa2c4b306a60b8c1b4815d0a1e1b3c1c8972525e61ce49f7c87724be)) (q (ReplayFast.packedGroup 6 0x7b4198926f01e221e4392d2f5256503c63de87ff01e1090629980b1113e5b7c16f854d256621e443b87bd0ffe469c1209447156d09064a586370d82571c3678249057e55a413d8277166602a40ef81ed066249bc078d6d705fd038e95997330a9a2baa058c0b12db20dccb8f86a9113e0e1436782df01c614cca46828d0e4a14fc4fd86c30482180431485fb2492218c447888b145221e443e80f109da4afc3b196eb0dea0cd4199810b0f02289c2ab97130b2207141fd876884831b0c12086170832105cae3889494831944b8d40e381625b641b9971f0d52227c1c287330d9e0b7c39289fb0d86295ca4680e30892185c20c84172b8e225430085fb2492218c448887902ba57ec2958a3b145250b427692bf065653aa51dc71d29ce48342bd48958e3a50bc93485570aa6225452095fb285628ea52bc6cf113e1aa4b8f96d906e602c439289fb0d8614ec448888d1452115c08f94e70952138c1e5855b256621e43ff86f906560c1c18581ef2bf6555420c852e8e4b1b3c1c286a92e3e02c444f85310e4a18042fd886302be28b2392d78d285e155c51e45318a6e28b2071c38505be038a120d48d089250bc393854710ca14c48c991c32291038ea4684492c9614a4300974681635e1c354889f070a1b3c0718533051a02c431b940d0d8607dc9d785cb2b8e1bd437b94e909da0caca298307059e126c4bd40b18d9e0e1435480e30a660a3431b97872db20dccb8f889f048214fc5928b2f118e232c27682cf0dea1be42e5833506661c9453a864d048e5ccc43e87631646155c2c880b1085a559459647258caa58142168b230aae174640e8590851b215c42a876123265202120c3850d9e5b641b9889f2f162ca2071d7870d9e038c14685d1275e55a4b4f83b7082e592c120824729e20b3c55945d1851a038c31b97872db20dcc354889f070a1b3c16f8b25165e13b429d82cf291a11242e88b22851b038cbc396d906e61aa43678457051a55a49b9885523264accb99952c851b115c3608637165e2334167828d14ea091caed964b02ba1894a54827b03da07ccabc81150952062c1e681c92b190a3616786372c31038eb6c83730d52227c36780e3051a30a459484ed281a55a42e596330de9038eb6c83730d520e1436782df01c618042fd87252492523443c84490ffe4dcc52b8b28a6e750349b993c894af057c43140e38c6e1b04ae396d906e61aa444f83850d9e1bacbc69417165250340fb93af023e102c1838a571266038c19f96f986825c12a0bcb292ad22ab28a4d24902ba5e122e8c55b282e50bc40e859110f2180421687ff2c961bd430e96f8851b0e14367978b113d02c6959887b105a1eb41c286cf03fe4a842e89149051a02c495b578f8a7e567abc6c54d0a6e50babc5c15f29215e262e5940d16495e1e37587332dbe5df244fd6df0e661bac44f977d8cbe1d6ab97c30706561beaa91c245146d53d6a0694f529e1227e629977d2db20dcca9182cf113e0924a788b2a913f227c0af95db155d548ebbe971f145d515ea2b8518913f227c6224a57ae66576c43b815d0ec2548c0c5489fae5e227c167863314ae5866124827704f602ac12486550c66525c15291d50bba1b042d29605079a10fa52bd72f2efa5b641b986a9070a1b3c59594e709c6586492488790ffe1bd44f7c5cb2819227ebbe96d906e65c7c354972f0d9e295c44f889d1406115c29f86c5023e539c25484e3081227bc43c87ff0df20cac183830b05ca5e1c0e581c903ea020abc3c4570d8a14fc08f84a9113a227c0c583cb2aa95e0e09289feaeff56141a65665870a5994924577dadbe315aba8c6a502020bb2b97d4fd18555c7e1ba96d8adbf5d241c296df2aa621dc8d3925f2e5e5c7cba88730aef7172c4148c2c995720a465556dfae925b7abb7c54d256621dcb81d25f234e4fd2a74d40d03ee4ebc2e5840b0dee0cac18394e928a55b7eb9797032dbe5d763ab8c2eaea314cc9fa56df8d9e1aacb6f57038eae5c0ab97d6152e5e5d44ba483852aa621f43b187310a6630a427696c118315d46b0a875718915cbeb9797498a861cc2b97d61506a63282b94c6ad2c395c9e38b82450c5a1842b6fc2df0e2e14d42a6844d2dbd5a5e0fd9696ae3f0d4c61557198aae49fab89c64b0aae537ab85c40909515c16041834d015607dc13a56b7ad6e158cb9749f385be0d7441d824513e55c0e1a98cacadff092413b56f18ab64aca43fd2af10fe1f6c40a844f0abe1cf43038518addf136c3738310adc70c4425356d98d9e1aa467456d78df24a1e0839286ad83155c2198590ad6f192c2b1873cad5f192c2b4873caccb1934b324ce985be0e14a4a872919d24e7ab54c24905495a9637396978cb2170ab49c07900ee0d32b3cc61f2a7559963258ac8acb703d4b2f564f8ca21712b19c85523265ccc5565617a39217123b9c5990ee64a822f3c5e70dce19441ed85c0abb71934aed518b8722462ab09c3d1084951961579464a8171b3c19882db281554161269504abbb051c0955545816615bc73054ff8d565bfaa7ec35316fd519e1989466a9db18c4a2cc6c328594ea6ad99620a73f52549b75235889a5162674c8650c12470c91a4cc98a4e46224f7d417147d20a637396b890031b9cb5246bf8ca21b9c2ee85c086db0b7c1ae435386a620a41cb8c5913de20a41a9839506da) (q (ReplayFast.packedGroup 6 0xd4c05886cf1886208427686eb0c1635343ad8541193220444228c4e90431c5c16f86cf01620f0462186eb0eb61aec31a96fc8b37112c62143db87060d721e0ca590ea6227c52c8571078214ccaf1841907b61d3405e8353087a14ec6118ab718ca02cc2ac84331ce90f6e52c889f078214cc1cc976a878329643a98a59113e15c437293b31042117435584690d9e1bac16f835309da32a41e086570fce0e841bf93e7229218aca6e886b0f861ffc96385cb0b865c340fd94f307b60ca409184db0a1a054c18395b30b5218dc4fd43c18d5620841a984ed1952296444f86cf229218aca6e886b0ffe4b1c37c85d30b9a0cd42b886e527661174bb283830c56537443291c310d61fbc2b886e508d20b7c38b93e713e2091c321883b02ba5d1420988370d12166c23f847b01de042c3c287eb078127c64f88d3f150145261a9838310421aac2768ca9165e0b7c41093e7113e29642b886e5276611a4375935714652d5e31a95c6904329643a9889f14b215c43a686e527660d4c6328a590dca2adc1c1824725d2317c32b84ed18ca308c974882118bd296652c80b123c245241a94a5986a6296435591e109da49c252ccb57113e117435584690dd629649a5934d26bb18bc954534d816228e29a5d69f00424d2a52cd1e114b14d2e31886c32b8e0b3cb4f93af281a07dc1e485f32df24d3297ac5dd0b5149c60588c6d19522cd28f0c75716ad452629d8c6c96af49c4b0a889e94b302c46364a5783da52a251ec62b26b927b632084330cc9227e44f8753113e27b4234874d259927b644f8a570dca1aac36782df06a613b48a48ca923c218ac393886d10d621943d687c30ffe470c96385cb0b9a28f452c86570b8607ec4f683811673091c3219405107527b6b6692a913d9296616f8ae516ae0e04a0693e714b128f6315872710de1d8c37293b30a8e16442198b39281a4aa451e51e194ae31228a4d14923c1208632184330ab202cc97a859103f620842e487f728e94c0630b85aca5eb1564059859105221e9c40d52e98d9e1734bc0934b258d478652b8c4ca2931d3444f47658eca0a4269dc71b0dca1a94270920f1973053426a4c998c6a1aec27686ab0fde1ffc4f94a5794ae14d4a7e489f8162227c64c8c4e99531b3c198837326ee1be264cc0b114ae14e46364a57889a1aac36783831a7528ee16f92e88ee31dc442b87fd13e75bec963489f8162313c1a984ed0d5602c436782df0e2e14d435d8635113e172c963970310ad227e29a844d08d216941df847b0ffa1dc42cc882918c1225612383548f7f1efc191486985825812392cca109d2326212ac11f282909068d3925f28ad038e360954881635b7c44f80b101c61c9416f838510ee469c12a824501c602c4b6f88691899038e05896df0d9e0904b32838510ee469c12a94f701625b7c12086cf10f21ffc44f86eb01c622544f98ab7166630cc31886c3258e172c2d285a72b6653ccb278a6318bd27ce05896df18452256399875a911710cc33440e381625b7c120838510ee469c07189f302ba1ccc29f84572b3e14bc20c84171296222a120c89f04825bc212ac0e301625b7c51b424181c602c4b6f952304aa0904367889f10f21ffc96380e301625b7c61982df070a21dc8d3835d02ba0b1c32a87330a7e115cacf964b0c4a106420b9301111728dc4a394f70d822cccafd8a3a861718fc33242558b9621dc8d3871d01c602c4b6f83850d9e0b7c1208655058e0c2c299888b146e0914a7b835d02ba251c4a58b330c621b0c33c82550b4a105c20383ce91170b1c32a8877234e0e1416f84572a460d74b25815d0c2e189433c958b031a0e9498382a68617090416386550b9621f43b18877234e21e43ff80e30162227cb6f83850d9e0b7c445835d02ba225451b8947129630cca7b86310d5613b459986790df21b0c216832b2dd61644083854724ba0c2a44ac53f08ae567c29785470c2e19e4216958b0b2a07040c6488b81c602c4b6f952284835b7c399927081e3098c3d840e381e21aac05896df18661b3cb6f80b101c603c435682412cca21e43ff8b33281a07dca73811f0b96138cb9740f18d9e5b7c05888952cca18dc44a80e30162227cb6f86cf10f21ffc0788a57111650349d786c30b96102c02086f50dee13b41958ad7130a53ac12394e9270e5b1cb254a5781c618dc07888790ffe02c4b6f86cf0a7e115c9b98b3281e321e43ff80b1113e5b7c36782df0662587437c85cb09da30cc360966101e1225607180b1113e5b7c1c282df112a295c43c96f094af0afc124863704ee077c13d83310d9e1f0c3ff83232c3a1be4a4b81fb09da4784152865501e232e42e68cb481e314fc22b86c101e1225605896df0481222e05896df1665038e058889f2dbe1bac07186a70d561ab444589ab135a32a45ad811f281a07dc9d7830708162252445c54d256621dc8d382410c6e571c445940d03ee4ebc2058c331296047c1838895867e0d04976970491170b7ca238a848483092415f94f11665038e07180b12dbe3134bb7889e81c702c444f96df0d9e0b7c29992cd0c6e1b04120888b01c621e43ff889516b607dc08f93730d460c3a44ac7ff0d821b3c198961d0df2172c27485a7198a077c22a80f091175b7c058889f259a09044d686370d82571c29986cf05be092415f956904f609dc5ad80a903be) (ReplayFast.packedGroup 6 0x19ea69cc62f1a714f761c193dca7ef02dc9a293f6af2b0654730487f8abe113c43f824106ba21dc304873caf271a0439452398dae48e2b7ac6c30e3a1064b7a56f78d861c7422e85710dca5bda9f3c2dd27cd5e46317952ca8b3118c23284570c2e5162a49c5650a294a4e432872c8ecf1d9c1ad4737a526071a33dc7370cf61a04a49467ba49219ec39b578b86ea588abc3c3852a4d5e163158728aa031b54a8057758b92170c1dc95b4aedf18aca2752ad84924ab2ba3c6c329e6082c1178308aa77534c1b492750d2e1a7417586190c3e0964b23953b076600baba1c2e904ae0dbab99ce4f206a066c7bb4e459c8a066c7b4572f879612a2306c6c30c1948e63239238ae3f157c3699382ae370f2cb2352ad8cb64ab2b61c71d2d85549636182e32e825492663d2d3198d516620c9458ae27161c8a640118f06004402b810aae1b1b2c3678bc08f3b087c15c87b30f3a1db400281e0839f01240e755e98e2e57a2b82c3992a1d50ee0af943b0d1a144ab81c44f02be1462af4c56502be1054af487d910261e3ea23868d0a3110be217956a837b057c20a81bd0f1e497c8d385190d1a4a5a952c6cd25495bfe328953aac3718ccb0d56fd860e5bee0e9825a972f0d4c5cb4c898ab23222b7cc35317115bc63a98c2eadbf1d4c5ea56db8ea62e0ab6cc35316f55b4eb698a28adaf105460a4be1971a02c45f056cd8ade3062650c5671941504e5f680b117394df6941937c88875c1c2219412ad77105461156af84b25a440c656118ca25a542e081fb2c215a6e299966582d65d0ca0756618282071c9498338ac9f02c45c1564b81622842b19c2b7056a1daab0ec63f0c9a2b4ab0cd15b034239f2b08c3d12c211a1e1c58686ac0b156ca2850d78f5e1cea855c37519d1394e86b8e53050e42aa343c73b0e72182434355e9848e5afa886d10d0a31564e19483d12d7547fe1c591feaaf318fc39d539b90ce4e6aab2c44d0a724c7aa96c24506ea21caa91c43329ba219c8db47f98dae1fe2914d22929b9547636a8ce8a3334a0c8e19198a9d31934bba54998c565372a46d4dd0a9e48a2a44c6c91a7d5206140839ca8eb0e5cb8e546f872e484430f874aa8af19541638678a8a71b2c31585cd2a2550b6a798306a8571fb4939541781ae02daa09c64b0ac61cd28f0c41523c12dc61c5839116e1502e36494892eed4e2629d86af09da1b249c4540588060f8a9cdc55528dd4e2e370870ea6ef0b3cba753738d624c729abd5ff2d354d4ea368060a69b203c92b94910e76205433d85fb26a54d2e04b8170a5531d4c2bc52718ade49fa8f0c64b269d465e2a986d310714656219862b0b22219c39351498d921cd288dc6c10b4d35460ed82ec9a7f15349c54d2f85b61acc4254cbf8e76465443b429388aa13e426d4217845a075c149820a839f085c0e74ca9825a04a437094d6980b0bac1b74b4f8242061a59cc0cd2b251b1608f86c527752cde227855d26112a0641a87d88d1f047c9d7868f286a0f2ca4c4a7b81da1dba52cc54d2a3929063188a40949f1b4cb5749f18e3a50aa2dbc6d10b6d1c36208870c90431ab49cd46bd80a657a2347c637023e4ebc0fb827d286a0f2c05495fa8baf0afcb7f43db8a8618e435e43c18dc65c321a9c68f07b60f042eb874d06a614ec59988211881227e3a48fa2906f0dc4538482187060494a05468f87b60d4c29d86eb078211a428285d70a660b7c38b87530e9a31949668c411296251c6028c5f0d1e1b0cb1f87e705ca07bc306c3a10611175e1ed80b10bae0d4c29d961518d9175e1ed80b106a614d462743db906e175c306844b07b60f0435586cf05be20843a9835316a213b4315872710da21ac432886f0f5a1f0c3ff91c30ec64b1c2e585cd169e195c37185c303f6227c3f393b306fe2ce453d489f8a8e16442198b36906f175c30686890d561c5c19883732db520861ed835309da1bac1e084690a0a1d4c306844b106e20843a4843d187a305c1c1843322992086361889f0bae183422583db07821aac3678c3d125e24b4315872710d621943ff91c3258e53a42e585cd145630ec1228375232e208241bc3db0ea60d4c44f84ed0dd60f0423485050c1a112441b852b230a49e421e8fa122f2161c83183a50756455418d911a913f175c306844b089a0f0435586cf198218ac393886b0ffe4b1c2e5940d2552293a422c1d70425175e1e0860d0896175a41bc74907064552410c6e32e1a47242d2460d8b361aac30688210bfa1c9c4358805108a20dc1a948458d9e1aac2fe872710d61ffc37a8ca9078211a43758505164e172c69783751077503451548218d561834367871705be0f6c1e0884b10060d4c41b86ab109a21ac393862b10331d4c61e460d8b360d4c37583c108d21414306881907b61c5c410868f8a8e1d2434748218aaa354240cc3530d561b3c16f8717107518361e085d798821d341ed459b89da53f21edc0b10782166c410865f0d561b3c16f8845113e32a44f8860d0b3217f4393886b10ca1fbc3ff91c308fe11ec37c86f507ee0ccc2eb8819066a1e1c08580ef07b527c636780b107822114355871705be227c6218721109a21ac39392710c5232fa44fc3c10162139c6214845816231b43ab88209077212c40188378aaa504a410c0b10782166c410477189da1aac425877090431bac1e084690a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x391448e86c906d605acb92889a910f2474009829f111202c4443491d923a0a7c451491d9c8a24644be86af00263b8c48386d519d224744b2929f134925964838e45123225f400986d526f62592771ce4506ee0dd446f93f11239391613c8946931711dc8b348c3a34a1ca41ba88c292af0a9c91082a085f70cc416d82fa9233004c3998279119e1d6a47ec557229111ce2ab864b2a35004e23980131299235e038803d008201d425194ef0951233e01f80410d8218c42d648a184c641da44ec62b0e59004e009803d0082128c03880750ea2142c22a88938d8212a2009c03d0076005400980410a7e23f448c88a1030e05c41cd9717265e1a5c35184a7113a138c1b385472e2e14cc14f875312ae1ae43549195119e0ddc449489d91ae0a7c1bb889c914324d445089578ea22502450c5330a7e23f448c895707364cbc34e94370a8e00f402086a30d2e129c2718071002a04a4b8b806f002601cc37586a9069a1cac3a9886f0d7202e43b191950b2622847224957807a00ec00a80132ead24662a1894691fb150c4a385330ea20a7c0bb836b12821aa44ab8919113a4d7447e49578a7e255c2a385550a9e4ecc372898a92af14cc29f8751053e05dc1b5894112ae21948e192831262244466b93f506ea221a66bd2a30c1e50ea4abc6a912ad32de0d781a71e752d5e71481ab1bc1277635184a893ab1a4434d84a893771a8c25349879f6632dc797495b87ee530a239c4730ea22532447c62b130d11ce239895b111d26be0a08ee292b724a4239895b12220d4c477495b88e6256a4cdc6e52915256e48e8907137625943a98c6300e201bc03a84330a1a11141cc838312b5261e2a8952292b700f40209143229a11dc7794957a84222324a9c6cb0b9a4b1a239c4730e9a0dac0b5854506d601bc01e803b03224c94af649238d525452450c8f312ca0cc44674473921a27744c393f111ca0cc40398071069a00f402080751142143423948a1930e0dac0b589af02ba277435593f1121a239419882db0d9e14cc66b88572f5d223e486898713ba0d4c49148099012254c2a9895a9013155c2b4898e8b7f16fc4cd855712ad16fe2a6856312b511062cd9452853f0afcb5342798d762d5a138c38b05ba0dcc9cf41e18ace15bc4ac41d783ae18c40228df7297a07847ce80db088107860f0829f04f2360c13881d7008a37dc0248f570462167c7a2888f04c23d9406c82d6853f18dc0eb41e19f56078449e427984e20114ab88df684e33df40248f57008a37dc14b8f6504e201146fb825d04c61dec6c14271808a37dc0248f57052e3d94140800100b21ec4a4b8d8283af01146fb80491eae52f4685827100f6036406d8f9d03ae0a6c14e829f1f12189c40493051f5619e43f381e117060e444ea41d7808a37dc13880db1f3a03546c180d91eca01e40248f57297a082c10894f303ae16fc2de8f4504f23eac33c826103c2228204dc09b017909c60228df700923d5ca5e8d0b04e248120f0c1e10cc63d92902c0b7004e009404c809b240a5b741f04271808a37dc0248f571a164c4c05c41e180923d5c0228df71a1652f4ac1865f00923d5c0228df7052e08b406c82d703c20ea47b941e184e6360c0228df704ba000402a8059294601247ab94bd000a342cac1825d04e23df47a282f303c1560e14b95830b7e57daab6c033008a55b2bf6c2870571459633183fb0575458e9109441041520be198882ea2c345848b2841f22c54586211842122c12c560588b14afd71b5416f887eafd3033c0e357e787da4862bf2c3f124315f8e08887812b495f3e06c97ceafc313742ba57df81de1dbabeec0b92fb7023c04b818eafb3086413182870f615f5e2ab972ca5a30bd40884a7b826629ea397c3750e5d31e663c92d0afab0524a3557d381e61372be8cc4d02be2f62298ca370a6228ba044c08901960282be7c29926895f36024821d0ed14c460769310af97086c18e8200af9309843d857c78222012c1f893b0a5b702243d84baf85be09145d74c13810e1ec241bd2db182620dc5b457c583fe318296dd2db06ee0dd459057c3af7233c2a49c41529255f0611280cf05795efe29d8c34af7b147c2bc57bb85ee5342bdccc4f0a6e3162b30c0cf2cc15ede16d8322996332c462a54338d865d04a194cb1a9fa32c2bdac40d0a195ecea7e8c54af6318dc2ef9608aa3f1b242a685350d56166c9be951eaf5f166c37c5487889e521abd6d17f1cfa107c8ba57ab8d52514abd4c5cb2ecd5e9e372845d2cad5e7e034806d0e9e142c28686e508aa595abcec1950b2545263259148ace7195c37196e0ab83066c82a841f20b956862f296e8a82300fcad04cc188065704a5349d393a6154c2af8cd893a7332c2a68cc0936b50444da89d2acaf013c02984e0a4a70b6c198846c93a7274c2ad925293a7151c4eb89d32f3d564e34e9656a82326d4607856f17c916de36881ff24da0e3c43d8879105a1f0cac985b698fb59cc31b85df29e658224dad411072e50444da816b2e8926e62c19040936b26d42ac856b199526d64da855518f926d62a389b513725e72a08cbe50ab2301a079c0f32821574e02995d295b704a456d57a581ae5e8eb4983aeaf430e441c98a96af3f05aca95579d82d65922ba2d7450c3a543abcdc14b28d50e7e362811f27fe0e7c0c5579986ea09141c497978c9a) (ReplayFast.packedGroup 6 0x11143a8801300e200fc020807304f221442e588af126a10ccb0685a90a1a24a431b859b05ae223415790ea84f309e4315894690a32494464893513da21043ff972911dd005600a894c8ee71ac45af46d98c565d62238c381289d11b67238287213900f60d081b31e5100ee04392d880630c6c85b40178eb200ec01f885104f2004c00b8073110a237c45189d906ee11b4105890705b609e44ec8711002622dc01e803f0082233c31880310b5225f44e285cb0db207fc3b990a908e23b02442c015110a1d4c47248858ea600ec01f8851002a229c13c801513c20ddc00988bb00e2005c039820b121a0d34198909b03fe00c44e64861a2c2399c734841d1cc9005613c8015128d20f601f80412b8e16ac314964285fb0dcc17e4015802a24d2404c013115d0bf61c4883c802b005417e880910ee1d84a4c89289013004cb0288ae85fb0054009803d008220244329193115e24d48cb892d26c60bf44a0480990c214cc00a862b0c7e2d7c358880910f620d4009803f008222bc464960d275e172cbb8888c9013010401e801510c214cc5af86a912824d8c4049197125920264c786d3002a202441c4861807a010449a88610d6e4d8c254892d0d46115c4988a590d625d0446448618d82235a427c6512b4120f61239796802b005449d88cf125119ee1ba867a88db1aa435888de802b005447740318c6200c217ec6c929d1005649d80130daa1c4c00a8759116e02c44568013116e1abc038803b007e0104039884f110a00641a688a9234a0ddc198886b05fa4faa14fc6c3237100c601f804125e90056018801525c6232200ac03111921abc01e803f0d86005423691b9122100c693686d50eb2250443c87ff0d5e0cc4bd740198d864b9200ac6c3007a00ec01f8015016246e444488511235005601d803f18c62144451401380320054009829f0062501c4774031806224c22dfc839095f1ebc5af429f806216fc0094031a53e0a7c01892e30026006400a8911111a12bc46446878c7e0e449cb44e7a386464c2ad8686895f0e2c9f3446b9d623c042c78f048033005400c93f108d623843598031002600fc02086b50b56177c4e484af135611349c2890905b2159ca0f44afa53e006600c846b123d006600c846b12110c2e43d883506150066257803104f20062257c29f006212bc3aa88a4895f12bc009863f08d65124470446d8daa42aa1f1c63f0ccd0c9e1c28375175d005647782790029006602092df139d00560388015008200c401e84e726c604ac35b801300de006401f807300ea0c9cb0692df0b5a172c2ef89cf0c261864314863723a60f8c31f88a508da247c1ca82a3055a20f2236c63f2f0e53ec43d8835110e199a193c4e7064e00c435b8041007e16b431b888c864f139c430846d10ee0104018803d26c600fc19385df2c1911b601880130082469c3b0978b25be11b2430c62f00e200540208031007a139c9b1812b0026006401f80750c7e2184b0685df0b960f8c443883d907a199a443c03d007600fc02082b5056e097c1318d931af235bc6ca83eb1103011c53d4861802618fc31780310d6e01c4037803f008201cc03a94fb2c1a177c2d685cb23a6184c30c88610cce0ab41518395122121860208031007a4d8c41ec83d23260c9a273c031002601c4037803f008201cc03a88f704f24b7c35a9669130625e42d585ad23a618ac31f85cb0c26186431b8897095e23448d283770d6221b48d7883506fe4a9a257d2e3006111b648d89cf27e2469446d446b8eaa00c2193c0131012004c36a87352536192c4af40318062218443291c3110e004c48e832701625dcc45e432780622184432919310d61ffc3e1846b0026391448e86a9123200fc02084e70b5616a434886950d2e184c318832708da220445e446d90c221ac3ff80131c8a247435486c9095e1be4198846c895f3914443837700e601c4018834d10c221ac009891d0d521b24389804105fa11b69c288ea85fb1ef419882db08da0bf423b8d24864f1b2447b897511a225e42e1833105b65ddc0fd86f90a8e0c9c2718123095e136c4b744e78062218443587ff0026391448e86a90d9224642e586f51136139c47b972911a1226e430886b0ffe391448e86a900261b242e586f509c61bdc432919310da20d423588870c5e01c400b889b066223ac48088f904a60e542ee86e7120a18fcbbb96450a8e56f495a489b90c22474009803110ca464c23588bd11b21774440c8db0722554a018c86110d61ffc43688351c8a221c3178013123a1aa43648919007e010417786c327e253042d586310b961bdc37a8911028a00c405888f711022414277863f2c66199a430ce45110e18bc48e86a90e520dd44d28e45123a1aa4443862f0e4e469448c88c311a20dac29c816b11a911ae72288870c5e004c48e86a90d922464389803d007e166444d887b10f221dc41687ff0ec2469439388f310c21bdc37a832b060e22f4468831508d5226e72288870c5e004c48e86a924ce226c394837512ca26969f8891092cb39140098887234a0e4445e489b8026391448e88870d922464389886b11e6004c48e86c92ec6226a479c599007e01042e585cd0b5216ac31886c3120a25e446d837724a5226e43587ff10da20b40098e45123a499c35486c90dee218418c88f2910f2464443829f112d221e443829f0026)) (q (ReplayFast.packedGroup 6 0x37c16b47b981ee597a2edc5db10661ee24b9c38f12e5451e2b691ca80e700e401a859b00e542ae171806f266142a64a39324a13b14fc698507784320c7417a94d08027004ca9d505780265bda7cdc0132de93dee00995d29e0b004cb24468f80261a3a771c0132e211ea600987a89d83004ca9544b3802612ca266c013099939a600996c69ccb004cb2e4e45802659ba719c0132c7d365e009925c9b2b004cb1d4d93802658d26bcc0132bf535be00995f88d7b004c35e4d3180264da2692c0132aa9039e00980e68a4b004c2924ce980264e425d7c013271d2bc6009925a94f7004ca834a4f8026473a4f0c013261927660099322939f004c98749cd80264c2a4e4c01325d92716009918c9383004c8f549ab80264af24d2c01324dd266e00991ee931f004c8fa49838026477a017c013005d020e009808292e707fc4b9497d84c64ada4bcc26304be365a04fc09f083525d638d974c92e748e492c8a4e92df004c9c886a3271e46840ae837f27f5259634d869f0d2a550a4afc6010c12435c393420d8cb6195c106494d80261034958494781b25e92008c0350021235e02588d692830e3493e4075819201d249dc0c52fd90c9e3178326926b0b8ca19487f8da621fa498c6a32b2506f61c381bc839f00dc0e7492da9fa504a494c6af2ac91cbe317872e924b1cccbeb491f8c3a5dd23fcc6470ff124762b093d092371b0c8ed410b8266042a48cc0ef2af924462b8899a921b0e6495648d987322362484c6c32775241e36194ea861f1b0c18748c988aa23220ebc04703ad24162b897a6920315aca3b48f98d5e48d247bc715258923ce369935e91df1ab4b1448ed8d865902392c59b0e4923ae1c9954491cb1c54b5f48e18c625ce246fc6c92c5d236e2a6951891b30924578410b81da042a00cc7e90eee028c000800d0031235e06897e691a31d848d382dd29c218041aa48cf802605ac2929648916306546fa48af8dce5b82443c45509f220f20f0c1e1129d21460d081b31e691ede23c80ed0266532a209c2190f6e5fb20f0c92710a224dc46781e10aae221c29d88cd0d62104c21985890b1a22bc22e892b1192250c364914910f21ffc37c833111e122be029804d00da15ecaec88ad15b21d6449f4413910e24dc2ab804d009e104c2bd88af1cea417c7ce81b3114f0e948a84413919e07844288937110e14ec46686b10aae192c034804f00d6117449588c912861b248a4827110f6244c3fb816b2bde0d3447884130662109c7b6845d0aae014c027819b036649fc43b887d0ec21d8c2cb84e309ba1a748d288d926ce2242443c9370aae214446781e1009a013c453857b11a22334219845d0aae192c02986b1127e1afc49c86d1253609c443d89130f5a5cec94f837f116223c405981ff110d23467cd8e7300a6235cae04851924e24dc2ab88d1119e0784029804d10a215ec45388af115a0e9446a8f3090a31174428853b11b3244c478892b016223244a148d587220e2c476485180a6014402688d511ae0e941d68851054212041c8838b1511235e029804d009e236420f88d71f252366029804d009e3e6c46bc1b3074a214246ac053009a013c489838b10a23dec1ce83752ad22242468c93703c2249c2ab88d1114e22bc45683a52e3923462bd845d2cc9233e398894a917b014c027845d11792326029804f09f222f637084dc9177050c0a086f8916b12c4aec48ab80a6013c22e960283c301340278579129e0784455899d12ba105445a88ad117649fc43c88770ffe497c4648df7117a064cb4289729193014c027819b11873e5420f8f9c917b26740298051009a013c71a8df70326146433f8685089e264426c92f909c631549ec88fe9177013402788b7834206746fb48b580a6014402683ad074a3cc41508393116922ae39881e100a6014402688ab009a013c4ac896b0a6e39f47d3819b036641a41d2915a9157229c45788ad075a0e941508f3107220e4c45548af809a013c2c68e7503363e72456c053009a417c714841f20ad22a62c4905e914f014c02697ac914b52643d79196914703eca859344861b1b0c186489b89864f32269c14b025204b426994d68113098c04448978026473244ac1d12a7e53cc15f916287630ec41f583c2911b0fcc01c80d102821da2444c3b108f20f0a443c64505221804934488588aa1b848f348718e3e0b8ca9047f580f601e42fc45b38b661fd42124851a28e397c20f914e907f3bd46eb81b51d1520f635b84a4901300d40198d6c8fb31ffc3e186cf06625ca419185cb1a61145e14482872165120671f8e33050a397a23ec2bf28820a8490e923a84d318b412182af04d10c26361830884f31b0c173830e80eb4854aba4073890219fc23e40718fb64abc40a88710a2e17fc396406f87424e82020ce1920160a1c80b403f8c6217bcb04401980720fcc0324013803224440098041275e004c01f804129822234038801325c639141ba880900e620fc03a8279070228ec957887100de1ca213cc631120901d600986c30c860abc41e40739c8a469c3b08a3b0e521aa44834071802600fc0208629298101be01f804100261b0c2d585cb298218c472286810d52225463187d90bbe20b448292a11381006600c8012802f374c75e828b1d9d005672190e505164262009c017127600543a88941124a01bc03a8017002a) (q (ReplayFast.packedGroup 6 0x101ca5a41d383a607e29cbc6970d4612829c8c229006a04f4a55538f827e050c0a28ea4a703025c04e82a6a6f7535ca8b537582ae141a90ac44d13e71aac4f94231a9e608c490a51adad8246b447e536997060cc46314cb7832a32da9afc07d28054d3e6ff8fad03363c42982c3d51096200c9164a19804a4c124f4ca1913d14cc60ec820e94a328540928a50a65b048c97781930336383a991ce23201e0a1c80f530f827a0504741530d9ebe3e447c68e8d019e012c1f597de980707642e44a258daa1b443698ba693d327a45124bf997f2152460140d981b2020a985d30b1ae6032c769530b819a034c6b849258e6624942bc8f30a60b008c17641bd8a9e06f297cc81b0b2536ce16d86d52e6936668d49578994b0144118808286db09141b6497992f236ca651c24506b918f632186410c7a2b0a5a5cca30a9a154c5a54ca396aa157c5a64b5396ca2d742a48b52973754d4450c8a104be099c6d448a191423662522cef52256422c17c8b2a90872e6c6518a45194a210c56752f58452050439bc73706794a9e1c592a6a5db44b4777847722754b961c88a0ca5c701ec04082d6a5bf1b8414952d997aa4b4e5e88433179136ce84282611b65303e5c1839107061df460752a7a54e2ef2663c55b198d4a9e1c18c0a96eb0e441c98a72953f2a949694a19a54e28621c0ca9f18162ef41c08af4953f2dd454f838f16dd2dd61c4838515252a961c6838707262dd2544caa507222a22969c9e707060e4455249e794e6279c1b88a88a58b1b5419151a3944e28c48d18a2aa57b03bc0768f1698ff15642aa8c7e98f7156c63d4c79a5a631e2958c02b005a0bb266ecf230336384263ccc79198e3372956cb6b05b62c424f4c39313d1286650c838113e94a9e1c4838513cd1c8e2ff867f0e461442952c6b106e65472841c55b2af13bae84190fb05ee3baa93ec38b0ab6057c9a6526f882e1064017525d866246ea7cdc45d12e92ed605e80bb004a01e41054baf882e3e6a433c59510ce1cb23bec77d175d1eae6be819b1ac11df6398874d0efa2cd49f88ab9071a1d5c6338643176a31642a7875518d61b3c2998543186a4974226859b14720abc12187aaa4bb0b8cb1b806f24b9499e3a68c4ea4bb05ec48451bb8d565eba3d5cc990f56204440f828f2f3a50e27c7c74d19c71d54635477d8e9a1df43aa87310a6618d45c482db18d61b3c2558cb10c6a1aec6278c350e2a113464c854f0ee22044a124cc5849a46ea643c4b9088e5dfc07283ae99030cc436786f8976b1d343be8c4e975f1d345c44b198e9a31aa424c4bf0a091e4e76183a51d411a163f796eb0d0a11fa3bec74d129e12ca303c6e1195213fc38744b980fe4ef2257c84923a90c3611b823d0619122e2578c590efa12e458c8607095e122c35184490a7e14cc6278b8917b6152416f8793166a46c463586a911ee1cbca1a8a388f270b7c358837311ee1caa3bec4af0a8631b225cc4af129e33a46408b190c0e12bc29f84830912115424586a3089214cc2bb8965175e46840ae817d06fe2ed42a485131712204440b8125100a1e4c7488fa31b063e3c25c81bf297e1df4aeb4bb5976a04942aa8e911efa3e8c2748ce323220e845ae82f51ee532062578c58963312bc22a8c428c0f12bc22a8c43095e1b6c5c444af88aa321c25786070da62c9a303c4af190e14fc3038b2892df28041ba8b188c0f3204643925d095e15342248533119a25bcb9b8b10895f320492e86070a7e115435884af198a312a257cc8124ba14fc2448455089212bc36a86d316f512be358853311b6499c25792df189112be2579196a4cf1ac446d8c36a4bb321c640853f08aa11242998c3916561ac4b8f8c44990f181c24586a3190e46c462a4c879902181c24586a32362321a662ca59187d321e22a853f0a66312c61f8a5924c23082640c5430c0e31a43ac853f0a86115462685331882319431f96bb269d23ce2a9854d198921262ee97668c0f14fc2a18c810892115462088f30a66181c43c887710fa201492f876310922cdc62648f38aa6157c66d484998ae13a42c98c8711e62122303d255191e49542998c870d92154c39a86070e7213a49be8511103620442c98805033a12d2640c53f08aa497461b84890d2a14fc2998c810d5221e443b87ff0ec22d7c6228c492f524a92640c6a90d9211242998c810aa6499c39a88652839320692a853f1901499e3f686a90d9213a42a984b5103a4cb439c525d8a6611249cc525bae16129292cc6c524a70e84908523989f2315291ac6450c7e506a008c0ef2f75001600380050006000400894a0a42b0c24172820aa40b03b4abe51f58d92153439a48d186e6234245dc541274d1fee06886f90dea22ec3fd46038c0e180cbb651ef93d602cc51351eb82d63c128f3c05103a238ca8efc6b50d49476e5c9854d26e9474e2a68b930e721cec40a9468a39f18dcb045165844e45928e6c153092e56c28e5c12524e546e61298395054d1cf636a8b93102a15343898535089a1444303860b0e7a34bc43b4b938a9a21f439c854d10fa1cec32586d50a9a21f4abc91cb23722e4a8e5c87d10de153429b9462a37321f42a6873b0eae21f42a6864b10462e524f9c4ed13e54636acb80aca2c70abcb3a5055a2c641542c49050a2c7162c2c7916aa2c317bca0651478ada04949c091469067) (ReplayFast.packedGroup 6 0x178473180e70dce57746f5821703261cc40bd8e0481cf039c5968e5b1cba1bcc2c792f4842f1b8c36f875a820708b414a889504164fc436182ef057e050419581c12442085c01a810723821a740818deb008e042c3c28193033e381473085270b46167c72b8e6304525752293c6270a4e4d5a081c22d04160afc14a88950656041c8e0803505de0b1410785af2442085c02881030c4e46344e681870a46027c1dc953d1cb21784025878913b2053472e41038d461a7401a832b0b5e168c2cf8e571cc617041fb8b512dce39749fc84770de625fc081478987de040c73185a11cae11dc08887890761040e11486f302052d460a68f7a969f08a4b764b2d9ef610449b640e78106039c20085c0957708b41054a8fad960d443c387e506f129166ba82f51b5d284e2ad97b31941274e094814b02920eba4a9d0cf222e198c892484388961e9636991468b7713a448e4269889a547a009c77d0d761d5c3aa87312e92004c1348c630d9229143a68c0f1706093431a86b90ab6516c43c85bb0ffe0e841d1884313a633142e5817d2652498cad9868585d624c22ddc7312e92004c13486bb0eae1df43a68c0f0eaa1ae431a93c123364e840be816702c633141d489d312623994b2c42698f4a1d543be86350d765d242dd82690d0a145484188790ffe254c5988b8512861cf42598c4a92a71b2496391bb12a6172c4148b2c8f4b1d543be86350d765d242dd82690a2a2e84925887b18622aa45bc8b25105a23bcbc0977a8d0b3154bd98b4315a22e7447785cb0b9a32aa134c5bb0efa09a428ac39307222a2a134c7550efa1cc429997490d7618d43d297b30d0a554c2cd8879257e1fbc3ff94ff16f60cc459340138b765d2439885330d761d5c31a877d0eaa004c1bf83a10a2a274c1348c552f662d0c5ce86c92aa6326c0928331259109a613487a59742492c43c87c318622de45928c27024a519a134c2690d0b30fc2a991970da621e440291cb170909a635d86350d92554c2cd86ab10f621e495f86850f4a1fbc3ff94ff258e172c92381df164e0cc417a8a1304d22a3a4e9c5050a660d3c6318b830d92274c41188790fde1ffc5228abb29fe46ec9b48b509577318c35c8b45193e4da4274911c948b5ecc65649d3936a274a421d729258e2d1228ac013074a0dfc2dd97490d761d5c31a874d0efa1d5442188290b962914bd9851518c61b2496388552326156c39c4515948a5ecc31a86bb105217842e586e706fe1cc42998abb02ba0d845c589f11832156c5568a2d24fe0abc28a4abb8d7618d438f94d32c8e59acad996a1004e00ac3528adb126201dc2bc80ad2b01291631a86bb10521c7c373837f0e6214cc5d0961d249221ec3d68a4529a6591cb3595b32d4200ac35289310d7228a460a9465155129161bf86e70e3e05741b089f10d4a112461591db1851210e009837f0b765d2439885330eae18d43a6877d0eaa1c7c5228363169e30ac91a8ba1249221ec3d6887724be21e43e1815d0a662e04421854d15752e06291865d0c4d2d3e0ae97b3171605ac5a74b2d965a0cc45c04b4f969e5eca5c5c44d23b52d3e5a78c4896eb2ec46318cdf15d12d3e5568c4b16fa4ba46234abb90862c94289868d18622aa45bc941d1859291635d87572e921d5431a8013074a534cb23966b2caa00ac03e9595169d1bb66378b8b18e65e0455d4013ae921aec3ab86350eaa4f04b2396532cd656cc9c3802b148a004c1b496550d3a01f456d86350d764f043ab8755148a004cb2a9425038201e403e85bb0efa5d24b35802b0042591c39885330e9a04ac5ba85a109664fdc63c8577144a1bb47fd8e7f034e3eaa512d7b318551bb651292350e6a21f43b185930b2a321ca6f84e90de61bb45668c9f1732594464e4c8798c610cc6104b75948a1df40098a250c6a1aec9e087570eaa5954a1283ad2e92591caca85bb0e621d342d385cb246a150463c857917361cd443d882d2345291631a86bb2e924f04b35802b2c8e594c9c395b30b761cc429987570e9a1df43aa815d02fa05ac0bb817b284a59540fc85a70b9650cc64383af06565dfca52969302964d14a1b8c790aee2e6c5228b75124a289a5bad7a116ea1ab4a0554378dce1372a19c15d270e56cc3aa82ad296a4d7c02f94330dce2b6aa19d5b30eaa31e42bb8a450a2a3ec6abc97772f41145643d8877106a497c1f185ff0c5a14545164a45981e24945228fb119055096ac283af2c1e08ec2d345bb872a4f04b3e82532e921cc43ab871f02fa16ec15f8cc48b771aec31a87552c8e594cb3583b50c4e19642dd965500f20b0c88752998a9a4a648fa541d866207fc9624fb1981e15345c9881527a9004e1b4927500261a7430f96e080270dac8cd80129e5b386c7d881a71e59506e78b8fb303363812a09d413035a065c0d48de0a827261c0ca81931bd532de5ab8cb7032606646fb4b57a82632dc5ab54139bf63c3c0da8fbca81306d48095407826a04cc7514f49843208947a45353a6a60282a01c13d0edd4c2630197348c2318bc1218711082a193ca018611102621b4984867f2841500e344867d263d4fee202831124550d561ba82450c5e5e4c1aa53eb82be5faa9f3c24927b318dc313467b848a19ea9e8d1c323260b7c1c29500a77b059c12c9275074a06329ddc62f2f314e9e12283752a054e7ea04926ca733)))) (q (q (ReplayFast.packedGroup 6 0x539c783817d088e05c46bb8f03012e00cc13183f9082637722f4c00b044a4f0c34e811f060e0ab417784690cbe014490e91d529e6170460785430f9204dc2f480610f0e1f4419e86eb16a517a6028811f1d6617a45a88c1383263a722f4c2810bd20a745d0c19d1ded1f2600593c300a2047c183921d0d3a47542e08c0f29e6089448382ef08d21f2409e81110f0e1f445d0833c981f047c0c88b5103152e8637582ad0cbe150c5a9c3af07321d6a5a8c6a3023e1b0c0be809109520ecc6bc47c9a9e60a0490e869d23aa170402886a30d42047c74994a727f20ecc6bc85a32626565c2f4400b8402002a2f4c2251de235dc6ee826318250806028811f039607249e1830723aa1a74351921d045617040418f7b07fe4fe2005c5e9055a225408f84690f923ba4852910300160e94885400b80c21dfc3d08321050a08040d4800b1fba05d46d8826301964d4a3e4c5e9055a225417784690f9227a418d831d074a42da3e4c11f0bd20ab444a82ef1d923bc43e483a51ded1f2609b831d23da1f243d082852f96002c0d48e9d02ea03c46bb45e9823e17a47498b4b8292241c094410f8eee1e0c08749e9827a533c08845e988d2072448381291eb23dd47bf83a52b360c647c544c79d66220479e41558d6a1692008c01102aa131c2c385e919fe05ec0cc8d0e898f0554008871d0e32352c680858f0b1a354c5a88d5482ab00440aa84c713d2352c2c78d530e161a4c1d08d0b033a35024f4c5850b0e351c38586931695131e00884c71a52161c69344c7898e27a426380111a96163c2c68d531aaa041c350920116a64f346854b539a6a0bd409d86230c2a48140ce819b03261e1c6a08cfb1a2a1f44be7817d1a4209ec67c82632f0647b2263c0110276055438d871f095a2d4c6a5858f1aa6131c68580ed1a6a55f43bf878b033a066c0938d4119f60c741ce829d1a3d2d4e2c285871a8e131c5a5c19f1a090a4e5a58b52802300441498d1a8d27100c263814d0a1517a62c385811a9105560aa82938ab62e820aac1550bd2004438e871b0e32346c6a58d450b1a012c1f68d5505260ea46948141095e355c1148c0e895f19d4383875a8527352c6a283ed00961c6c34987191a42311c694870b02b21d6c286879b091e340409d82930432087c68f84af1a39311e6a283ed00961c7438c82250282303e2a2829381a211a4249848f1a02350cbef80191a2a05f467c41558bd2186c008871b0c2a1c7c38c840908220a4c33c875b09fa1c2c0aa92cf0096346c6a58d431aae34a469080d1007205048b2828117c30e741d742938bd200445f084f707460a4c607871d0e32345c2bf85451a31303e2c381a51a6d2f8638c80110bd20ea420884090e3a05549678d1b1a96350c6ab858d0072355469481410452235c3c28be10a0215125f0c3a91a52141423484931a6a4b4468045e980221a7c34c84d7259e346c6a5858f1aa500460088c0f075a0e941d58be11aa634d42c48d5502ee060c0c08c72802317a40088c0f17c20eb46238ad90e1634a43838d570c36185469086790cc60e946a08b83273a0c6c6854c478e36186c30a87190a021044af0875a97c300444f4c71d0e36331a2f4c0110e3a1c6c63c829385261c7438c92cd1aa90a4e38e87190a8900460088c0f074a34d46448d2d02ee06c4686401180220a4c07d8c6f02510046637869f0d32595c607871d0e361c644f483ad0bd20e941d580110eb61bac5f0857f0b06311c6888d1309f21512623c6eb193a311c0d88cfc993b06c46914c4785ea246409e87870fa20cf410a81cb01052f866908d291a2a340417a8225123204f4ae240118d4227a434f86992cae31bc1d685e9075648041d2871b0c46186c30a871f0e321d6433c8c9d01ba563410a823704ee20dc5f08d291a2a34046a08d1d188e00425f0c71d0e3e15342ab8be0993b1a84900871b0c46185438f871904f620dc2ad8c7297c32f846424c7399f234846948d151a02350413182f5027a2a3a4f4c0f3052517a638d86990c36185434987190bd219e43ad83ab09fa1c3a2f4c69f0d32104420284d685270eb41498c730306060434f869909b61384637871b0d42188c30a871f0e3209ec1d283ab039648044f488370eb6156c3758d411a1633e46908d291a02002618d800885270a4c639869f0d32136c2708c6f0e36186c30a86930e320eac1d681cb1ef6327444384a90eb60c442f48678993b1a84900871d0e3232740ba92cd1a1235540d58d12993b1c7438d86230c2a1c7c38c827b259a20dc2ad8d54852731cc34f869909b613846378c0f0e3a1c6c38f871902e605fc1d283ab075a072c4f4875b25b20a4c9668d1306a234f24f4c6230c2a09ec201871b0d42186c38f87190eb219e42869411194a4f0c15188370ab635045cd89e898e7303c6398c899a6a15fc6994c7382ee34d468181ab1a1931be34f86990292055c26d4c4786360c646858d1f02923292607cd4b0ab6352c5d0c71d0e362e662a78c8897030fcc96b4b5189261512596c26f2d2125fe02480451c29225644a897f044e0864852497f912a424c10e90d0912b086c114822521311e2610e822920150a5680a821b2065085e17a82f920f5040e0228d7f1f023e2c7c18087045256bc961888c81cf0cac14a822d112a241c177820b058e0b14107922100a2040c6eb811913b2) (q (ReplayFast.packedGroup 6 0x36b487e80ef021e02222e7c2050076002c331865f2b9e11a408f8ee105de40b409d81110f0a1de498b853f0d8a0ab448390fd0b9e05f40b88dad010a181a2e7d02d1fb21bbc0c98f6c86531d6c27c85771dbd0816005866300760ca44b48c1302ae047c36193c3060e1a8c92d8205017e03140658e491b5a0134bed958d03e202b2102cc13023e002c331803b06523b841138469074a2d2c10091051eda427c030888106420a143bf85cf0f420812609c11f0016198c01d83291dc200d411382ef08d240b498b813b02221e1460991110f924f0a609c04b2fc90ca619480e50cbe4b544b4c96927910ca632f8328956304ec08892172fd125a635193c2878704ecbf1437d87ee220219cc7491e010ca69e186a30bd100ee194800b044e198c156811f0d860bbc234865f27860c1c351803b027a04444f487870fa20cf437585cd0672150c00380bf05660df45a5820112d2235a1becb530eb653ccb5a8ab0800f150c177813d08d204443c387d1067a174c37986eb0f0a1fac3c08035023e0c1c483865f04fe4864be6800707860df45a582011ea6123c7a7437d96a653cc793922f20210ce600582ef044e00ec09e846902221e1c3e8833d0dd61f944f493c30d460ca433182ad023e1b0c32f925b067202fc06282b7088a047c177837d1696080446bc8d706360c741d290b091af3d4418c83a51f050df60c590371c460df49a2872116a50ce6005832900764f0c351811f0d8612a41778227027a11a408887870fa20cf42e987850ef21e0401a86630cbe09fc90c97cd0096000419c85e92ac22d2c1008d7b1e96181e13180a086734f0c19c8b4b04023d4219cc7c920a100ee9e186a30652002c33182ad023e197c19c8607007602fc46b930a981f072c4b4c4471a5631ca01dd3c30d46181c08f803b030e072c5a583a512d22d4446bd2d511ad2d4674c81a91de525a60e5811f1d1a25a446bc447080e4fe2303c11f0d86060c6448eac80770ab4113811f05de05dc0be8ead075e3a9c6b688090c0e098c7418047026e1e4c757848f25aa3aac06d83f7007637423c9c3fd2aed0ce6156800b0cc60ca49e186a3023e1b0c32f93c90952303c46b819103962d4432f811f0016198c11393c30d464f2419486c30952303c46b819103962d2c1008969026e0bbc1d2879306721f3c3da8c131ae63b1477982850572098c7764c13823e06440e586c327861a8c92d865f0889303e08f93c30d461b0c254818b031e2d2cab08e8d1d3206a41d28ef296a34b54985479386360c743c94969a5aa3a3246bc1752ac23ab23e2d5cb02550ca60a080cf0382002c1138663023e1b0c17784690cbe4f0c351832904fe1f140c38c8903263a6213fc11111021e1c2e9827e8f8b241c362811f287e1f1429f817d044e05c40428097033e066c6ed8dd51ab21d2413194810f611f1632f866327861a8c0e085e90382047c0c8819b292e37623b5c19d1bad0ca69e186a30282070400582270cc60ab408f86c305de11a432f83290316061c2a18c890ed63a3478e81110f0e1f440cc8197067a3e747c186eb0e921d6a3b5c65f03821bbe361890727861a74623811f0316150c183875b075e2d4c3a4874729e6170c6374329a7860b644838141019e070400582270cc61b1415682ef08d2197c0ae876b006a04444f487850f0e1e043e88795067a071c37986cf0dde174cbe692190096011446b83af06fe0ca43e087c50ec21e440df85810ab22d7c5a8854312d12d463e48f9291af04a4917807f00ee539c2238171012e39c23b5c11f0016198c32f943f0c0e10f47464607a7861a8c350811f060e241c36286c324f248bc30394e7279205c42a1875b181e1d1caff45e9823e1b0c0c895610951104e14e81a71c55002e00586c5023e0bbc234865f120e104c8198ee9019e04ec08887810f2a071c2f48f75033e064c0cd91251fba3934b038097223205c42c6851f224517a69178129223e12e42c791188827241c9e1800b0d8a047c1778469044a17a4209876b11ae27a418e901503263f2246bcc131d651dae112811f05de11a432f88d70a7e05f43b589e900c20c743c29015215e36843bc80cf04c6028404281708ed704dc02382250cbe3b247598ef116a235dc18e80cf04c600cc8f6876b0f9e0fa421b87b51e0624ec22380db1bb9235e09b82250d46047c36182ef08d2064425487c92ac2327401a89e900c20c743c290152176235c85f4c9d9d663c0c785858d16a308947648eb3063a5982209c5e90016197c2098b50911b1e044464c89a9625584639c40d094d2d4608f818b0a86061c11293c30d3a241c15686c305de11a41d78b51027a04443c387d1067a1bac5a9875b2d6a1d24ab88c6f1bf23c940ca8f3c98df1a8c917812f27f20c444984b519d262d44623c70f0a0613e40954b519d660ab41d78b530eb61d24ab88f0d03463772209c5e90016089415682ef08d2197c209813d02221e1c3e8833d0dd62d4408f81910a7e150c9e186a30d3a1a8418389070d8a1b0c1d7875b0e8e1d240b89357012e303c79e8fab034637e2607d5870b464fe25a8c2ef044a002c32f85e9082604f423481110f0a00d49e186a3023e1b0c0be93c909521f24ac38f3d1f2e235cab08f9e8f93014c6074413a7861a8c48386c5023e3b247498eb31de201240678141025248bc03f80772792) (ReplayFast.packedGroup 6 0x1a7435182e509520eac1e5818b012200bc03396e1247627323d4c11f2792128c35185a1061d1e2e2fc9673010517a608f93c3120e0c1c35086a305ca08dc1ff8543030617a420887070eb617e41d783990cae07dc2cf9621231a565c73282a88463002c156811f0cbe4f0c48383070d421a7435182e5046e0ffc2a181830df6104438385f90eb607dc2cf83af0732195c1189597231a1ea415446fb801617a608f830727861a8c2d093f887ff047c36183398b4212a2180c6c30d4908161f69172824f014c1ff8082801733f4005400f9b02098c7bc400b823e003c0c3800f0672002cae7811f05de11a41808127040a198c1138ead1f723cd4099818b206e123c8fc8d1e840b049c180800f0672002cae7811f05de11a46878eb31f7e3cf4099818b207e123c8fc83a11102412415a8a8e824f0c04007800b06720564ae7811f05de11a432f81270a8631bc19f83a1040a198c688813b1a2e135406a877b1ef609748979145151e3fba26ad4131c16104e0cd8f1c840b081402680d50ef6020c9ad9571121a0ec699891d5061d0c0619c81270a86120c005865f055a0e8463786c313a60b9c4ba93cc824f46d4007c3392b9e002c08f84690cbe049cac383010322150c2478c6f23f2003a180c00b2b9e0ce40939587023e0bbc23483010cc6089c0c8848f0742344c00283f71f1a06748a14301824e0ce4005870b02b2138cae7832b023e0bbc234865f060214cc2a1848f090631bc1d0871b2b0e0ec4209850b0dca13545588433190e308c5bb86cf0d521bec9a18b5e89ab033c7788e931aee3bec1318047026a0c141f98ebb043e480a209c0cf07d22e8409d81110f0a1de42098881033a0ad468444139b0a3dfc131943c87633e7c0ce915286034efc093c33900161c2c0ac95cf023e11a418084130cc63ab426a8f35026603b4030877f0f160ec428584ad024e347479a88510642388c2f4900e876311a43318ead00c21e143f58403081241441d8904c89ab561c19c4413823e05f4385815908d23acc83595871e7a04cc07680610efe1e143c587eb09aa142c2568127082606cc1908e2b202a17a606a899a89ab0fa4201840920b22224827441387424122180c6c302fa0ce4005870b02b2573c1778469019e104c331822709aa17a468b8d0511020fa4285819d033e066c3e483010742451469b91e522a11f2608f830f0f92525c7354d059a0a3e443e484030a161314a2e45e9823e3a3408f819d0bd133ee361815900a207444d2925b060a142c37391d48bd30e8477944d5a682002a209c17d0016573c17784692682104c26a83a1156216347d4819d22b913567cf819d0742454a209c00b023e0e845d043398826047c0c3865f001613542a18c6f0bd2104cae7811f08d20ce4904800f801e198c1138f351b1a3ab40658880801f1b0c17784691a1e3acc67d84c7001e013404b91f3060247540e889a523b90ce632f8c6f05de11a46868663044e0ce400283fd1f3206741d0914c800b04ec0888785006a033c44092191ef23604131800486733a340ce819f06723bca686c0cf1a3634343c287791a422ac42c7913d1b92098c0524d21a2fa3e7c5588585033a460c3a491529a373c0c7788f071aee25a4131858f2fd21e54961957e8bd3002c20984f3823e4d040c344d5a77e104e27994e72b9e002c156811f0d860bbc234865f0826198c11385e90a8631bc38d84d51a42346c22a86e527f2136c26e87490622525c4ba83052d6a0b942d3822f2a9e082a690cf3524123ab481b8fb90266347e44082b7151e34761d090409a37089c1778469019e344409d8ab102221e1468d8ff103263e6268dc13b006a15d467c4d119d32064c74644d58a8631bc38d86c309a917a627991b4882713ccae7800b023e1b0c234865f236a150c637871b082613560a5950d0dca1352209cd0f05de17a4688903f24123efc79e8c13098e087c8f982b5200e2a3ca7984132091344609d83a1156208148ac877b0b1e09747fa9137151e454a2f4ceb31d3a064c74944f3823e05f404893c908b2116c65585e90cc64f2422a811f2b9e002cbcd94ad094647242e382ef08d20e842798d151a22345c79a900f20b641042d884b106422e9a68bc035044e033c09d97c69a2341548b445e9ab9e343c9e48455023e128c8e4800b05de11a4bcd85e9074234448ac858f0b164602279c3a11a2a2ac479a90512412416c07684b109e534567568d139de606747464d1187422ac45d04cab80a232aa687c0cf01a641825d0ceb317423a4a686c111021604fc7d24d0b808a37ba007cd910196003a684c0a51b75003e8038f3d1b22087c130800f1101340e1f888809a0347241ef8cff877612a267ec3ab001533ee79e903f1c5636440628263010e4d4a67cc3fd0b0a075c90c4cdf808a068c0cd921907fa3e8a639ccc518e639ea662c1a303363eaa655cd79005e07441874ca18346066c7484c9d8336360a639c5851cfd31be1a1875a982704fc0998f3692d304d40a18e8e8f43066c0d08e8a8c0f05c49e089a52da917a68f9906720b20fbc26345cf833606847c54205a826506c0d08e12821f039496a811f01ca34ac251403b80760564206870b29de17a201dc11f0322062c04893c90d4650d4b00400b823e1b0c17784690cbe002c331803b040a173c0bb818327861a8c6078ee11fb2))) (q (ReplayFast.packedGroup 6 0x39dc7338df10452256a6a3cdc51b7a0df46c04d43827604443c28779014a347a06cc04d01b134f60ca8fce87ef3b4c76d8d711d960fdc7684d37806a0fec44097cd1e8d34ce02880829a5b344c80f901d23f2405c751920b1b1204f400c437d84520df2693c13b02221e143bc8171010a028a68fcd1f1ad6356c6938d629a3f066c0d181a11b061d246bf4b4f80c204449878f2a87ef050411483f700312a6e75691f91d4a3a0c6b68eb31d5604dc68f430da826506c0d0819d1bbd00ee186940d0075043e1c18a9a81bb07c419f8306807700ec06e80d7023e5f7206ec03b0cbe043c01d80dd075a2d3c9e486a307564f0a5a7c11f031e561c5a781cb0392047c36183ab074a1b149e189070d46496c041833b03c205c43a8976b15b134a6002811f08d2345c1d5820111292d3e1868005023e0bbc2348215067e345c0608d2901822d3c67dce3b1c8633ec6f240c18182033471d4d29969e374a693c3fb04522202691c061022204fc7b04d21834e3d7a68fc22900312d3e01980452bae1ddc3c18d1b1d0e3b4c76d8ecb026e2d3a68ec23304720c1a68dc061022204f47ad4d179ae235846d58da71afa031c67d4d15887210d460d40dd807603740e48d150756047c36193c30d46496c19d80ac9a2b047c19f81f583ea0c1a689cd13019203446d34d139b12033480f4d119a2234546894a8f951e388a68ac0cd018e3572689cd8d0182388a688c0c901a2030c6b34d0fa1960c6c86e45e1996e178201dc11f00760642684d01f204e3ca467dc3fb110132ae0da905e982720942c3858d1cf92a3e42890409247066c0cf8e40915f08a437d410b806a38647118de11c5604f4023810b04520fec9d848259be2067c73a476f828204d47444339809a03540414231996e4d3a01dc77b0672047c0c58091115e0c341188343023e0ce400282ef08d2197c1d083a900762a3c38d8ba116a22e8423488251246385c794901f204e0114a0380ed086e1dbc8f8821d19f640225a8cb5118a92e86a3e944b1c752d4659c85d50ba61bf41e188811e512ce681383c31db52a3e32f83430e621d6a491c7a91c76163471f48af823e2226ac3818a904b3b5c769858d1d451e8670b8f2903662092118c11f0d864f0c35184a9079608c44e6476b8f421dac6e648419c2e3ca40da90248f5300f40cd8f5c8dfb3a8c3d08dd287ff504c9a74339a7921a8c08f819103160c3c0488cfd023e2222186c33906190e9e7e58fd11f863a5c7e78f111b0e012410d80ed16710ce608f86c306860ce48d8430d8b96047c32f830d07b61ea445784e30e1a0caca1a81f70d1e42ac34e800b2ce65b84489861f0c7648ec1d3818b02ba0ffc45c890b2bb6278a1ffc62b29ea21043ff89430d521bf2186c8af0cbe0d043d4841129de1ea43868341047a047c36184a90b420c340e583fe861b047c1878e4506190626b398657031200ba457c11f0d864f0c19cc3070d460ce2438c40b0766177c1f043ff847a047c36193c90952496c386949d231e1e2c0f0430d823e1b0c254819107961a741868067151d0c36205918f06765b8491d80ac85730b941738d791cca0ef20c4d5972bfe062215bc6c3061a47742fc42b59d5a3a340cd8dd885630b941738d79077a39942ba423180ce35e205ac225027a0ae2007c31d2b35002e32c96e0800b002c1ff823d0e1208c4156811f0cbe02d4002841102b25d243ad83ab0f1610f40c3933301d1001632f82ad001608c41ff80b50e121ea42a1811f0d861d6c1d581870f9a129c351830f29e6115422c948309e60e84a7385cb05de11a4a1a859f03de21c48eb933b00da0fa44d28097001e27ac1588a35000a198451b8a2b145a248c5174005855a34540029322801f0abc15a82b71a1a3454440800e90e31c6c32b95ff1b291f3638d823d023e16848cf830f2ce6195c2ce83cb2bfe35e205ac709023e02d422a87cd03221ea42088ad88f9b115c22d8459023e122cb8b865b07420eac0c3934b270232ac15040b5847a1c2408f86c30f9a104438681590cb2142cba488af10e21d6c1d083ab01064774b9f8187016a0b9c0b847cd847a1c2408f87a927f2150c2d0919f18de0c3cb39865706820e841e58d79016a463a3e4c13b18251bee09e94cd067917866e78e9503363a021ffc6c50462002c08f86c30cbe4f0c18386a10d3a1a8c11b83ff0a8614fc37d84110e0e17e43ad859f0cae4d5c0c3815703961e2a15cc7cd057113565a88e8c8463002c118823d0e120ab4361865f0f92150c637871b06820e8426a84110e1a123c241850b0f161b8c3f391dd097e035418282e52c42553c2d644d58462197c156800b0f92150c384834118de14fc11e811f0d862e8418785a1094e1154684878b09aa01b42f08661023e0c3c38d800b0b96167c8c6865b1a1a0abc51b8a2b145a28bc4918a349a1b54dc5574d0980ce029c67ec1ef1349135632f8231055a002c3e485430e12047c637834117420c3c2d094830d86129c22a812b074205f40c1823d23c650443c5806d09aa178605481eb134913561f4811f061e002c15684690ef617848ea8d1509aa33f40678d05818a388a26ac21909aa403a67ec8811e6a3c7409d930c974308f435193f90816467c3c5967307962a3e0538d788f931c243d484110e1a05643e494ef07fd222603389cc8f93047c361830f04f2) (q (ReplayFast.packedGroup 6 0x49c5d082ef08d21a7426e8b510aea0f1a2cfc71b0206047c0c3803b0a7e1b0c1d087430e8e0e5c18385a326ad12be09383c107610ffe2198926878f0d441e2c7a91c750cee1a8833b21d50d462c3858f21e50cee2c290ec820700ec2448005043a00642a1865f02fa040c637875b0bd25b9c9e1410386760d041d08d470d86040c4e9433b8bd21bbc6a3421d87520872158c3c7005d09fe1e38d7884ab220416b80451bc108761d68255023e006401d853f0d8a34749e189070d464fe432f8543060e08740c3934b04fe0bbc9cc833b0b425b9c3ad83070b460e8c32f890705624d7c094876a85631a7435086c305610cee68888091ba23abc7528045271e042c2d08eb284ff095413f42d7806a55ca13fc65f0076150c00c811f1a3a4f0c18386a327f208749cc8d11006a061c34e86a1120e1b1429f86c305de11a42d083cb0b465b9c3ad82d7078604ec08893570f0a196c3a2935f025231ccb0f822904fe337c67c8df285af344401a81870d3a1a8418389071a3a1b0c177865f24120ac4a7982d726be25fc0338d792bfe04a43a28d592d5a2d3c3c493b08563196c9ab421d8d42037c13782d70b42168cb73918d0cb61d6a085c2290f25040e09682e712e902169c789ae8033197c21e8085007600140858019056208741d580050076021408580190562087408f901f030e561c7af819d0205087608f853f0d8a241c15b817716963f3c7af81a9074a4372081c3a121b9006600c83ab00320d041a182b1021600ec24784830a7e150c08f865f030e025c10e84110e1a040cadc421d82160ac408f8187012e00641a08343067e0134042803b0a7e150c32f83a118de1c6c10e82a90dca0ca630386c3020108767bd83c10762443c9a241f59d464024813821d1a110066158810b009a00ec29f811f0d8a241c18382b70392072c00c8411046e020a00cc085023e00ec29f810b05621b1448382b7040222545a581cb03920704026848f000a11a41d2830503ea020c1f48329003235c2194c0850076001423488811ece001c7ad41f5823e07d2182c0cd0872368c6cd8da506322dfa15bd34b030d0ac6a4b810b810a047c01d800506520c1419f82b1075638ec074901f030e042c15b42b1856238ea182ce3b120e0c140bb8b4b1a423f3a182d01f245e0ade0cd8f5e8563060c0be8d3d203d040e373834302065b8436183a118de1f9c38d82b705620c14980432986a20ca419f8085023e00ec24784830a7e150c00282ef08d2197c1d583a118de061c074810b06760fa437e8d4b0f0a1de43f583ff0f520f1471c43ff9b12575c70b433b86820d0c19f850b2ac60cec37296d502e10d46194803b02fa060c1a08343010a123c2418543000a0e841a8807b09ee0ffc0958023275e02b21ffc3a107fd0d4632f8c6f0d86142c1ff8693098634ea194c11f0076150c32f8307065207240e58351046e0fde20887070f161d6a1a8c3290cbe001401d8085095e2d2c69480cd040205dc0e083a505420d4200ccecb1da200647434351810a225408f86c50076001432f92d91a1a0d441c38ecf000e43221a8cfd521b60d4487243298cbe001401d8085095e4f0c34e86a1023e0c1c362853f0a861b0c1d7818706521c1c3ad859f0e8e4d5a194c46905de047c002865f007602142578d13120e48bc3d58307091e14fc2a18d2d06520fdca798d1b1ab20f0c44a8785086e55b467d44af823e1b1429f854305de060c0be83af0bd21bbc1948d4707390ca61d7846916a60e6437584f918f215dc87c90cf115e3b62042c65f2af60ea404241038d86184c30d83050b59002e00589d881cf00940148170810b4f0c172869d0d42047c18389070d8a347401d853f0d86197c1d683a31aa6061c9a583ad023e197c17786c30076347418393c30d421a7417283a31aa6061c48386c5091e14fc2a180e7059a040ca1480850c26311cac8874b0eb5040e03d84ae810b0b1410583ad1a220e8c2348a9b075a34441d184690cbe00d46ac81110f0a1e043bc876902e2021408183290eb6256c0518d1e92b7396c0ce8df0865311a437584f90ea215d41948c791c6a086c37d4769a3f225fc14a876881cf0eb432f86c3023e00ec68e830727861a8434e82e50746354c0c386c50a7e150c08580e7082212be383923d095e195c2cf93568217013c0a6946b09ee020a073c3ad0cbe0bbc361811f0076347418393c30d421a7417283a31aa634440c389070d8a123c29f854308d2349c6aa84f70a021d6c54d83ad1a220e8c32f8d591aae042c07382d704ba350c4ad8e489ab304f409d81331e55349e1d6865f05de1b0c08f803b1a3a0c1c9e186a10d3a0b941d18d531a22061c48386c5091e14fc2a1846909f6140c3ad8d2715371dac54d4d2782620eb468883a30cbe04443c287791aae042c0b8808501ce4d7c12e80a11a86359a073c171013a196c15580e7033a349c6ad40e781ce391a6abcd570207066c0d081031ed5355e02281110f0200d48fc87691aae082c14ac7890529355e2ba93b29aab0cec0b84d53891e150c1378b2d0ef6037c16b8027012a024c6a984110e0e48f4257859f2ea9354ea1486130556475493284031ef613ec1ef4d4b80c2044409d8f288f571eac6c44d4787fe1d24118437d9da643bc87390cb06fa3d7a00cc1370031256e0a081110f0a1de46a380a1010e) (ReplayFast.packedGroup 6 0x583221bd2e326be142a218ccc51c2509ae135819303323e7219dc0e32a7d0186030833a8217011c08543b59c0e066c78c43b18346377a1d3c5f9046e59b2158cdf110a23e0a135cff3033e3c720f1c03901a20ac20c4c0cf1741029e3f380a38cb64cda02ec987282637ec0d98f0e80770c64793401980ba2e82007c193033a067c7f54007892a1024242848f092e1d4438d8005000e02a40c5800f0032142c372976b024e0404b468745248205c200cc005092e123c2428495000e197c3a8800f015605641d781890145003e0c583a30e8e09ac52b8328800f197cab080070ea200143bd80a7055a00ec28497a3000a01e424a84850ea20aa44ba936b091e125c234874906520e840e681d9052a003c0858f49003232846e64019819e006455882d7182610dc0f181a3211d0cee00c8110801f3b7c0cf819b2d1238d40078dda824f1b943f38126852b04ec3b7420d9be2198c6fc412786221382053c77b0cbe001c24a84850ea21c6c106823d00ce037c05382a90fea1b944ba8657079616746a38101005e076c1748527024e248c0d18f64847b1c6c2ce82552319083624a8485091e125c3a880050076037c15497a30dca1c6c0c5810112ea1d241b087cb052a169a01dc48f092e2732003c007055a1254242848f092e197c3a6820d0b4200ec05594a9031648ec13583af02b208f41fb426b8e361d241cb8743052a14a49ab403b8cbe1d4410685a1000e1254242871b000a167412a918d2d2609ac002871b0cbe1d34106859d0ea2121424a8255231a0aa44ba9693000e55843bd805d0b420ab4247849708d2062c1d78b530e920ca40ec803b00833cd46558e2280771dec1568d0d00820abc01d84370862306a12ac73f0cae1d14a5d93fb09c1083600382ad081200141068227043e47cc905900702b254fc055899a841b197cab08007055a12542048485091e125c002846904aa02ac054818b29920ca41d7815913362434b5a80b70622017410690511e6a3ab4681906086531c6c1cb87432ea1095632f9561000e123c24b877b139a1254242848f092e1d44002846900f20aa412a86e512ea12fc14a936b0b4d0a5638d86130c2e1d2c294839703160404bad426b843e08947ff425585521b9402e84e10e922a3c106c663065107d63e586a480bb034c68240078ea2001432f833b0812125c2349561000e01742d08ffd0442529480b405d80ba08540fa920b04aa01440ac80ab0105001e10a8409091e125c38d80df0752062400394c90316391414a806901220afc1358273041a56fc31383b5005d095602e902703ea54fc8f841cf84761e2a01dc03b1d0600649878254807704dc4408e9f0076073c750433b874e125c00284690cbe558419d8ea31e52407c68488810b4210dc1d88ffc8677197c24a848f092e1d4406f818906750e9e3a883a70cbe168405f92d5092e00140c48ea3203e3ff421c83b196560be480c4189892a1024242848f092e1c6c91e823b0dc659cc32b91dd031627348c7810104d609cc1e584fb27b206248fd8c02874f197c05f92d5074e345480f43a7817e1254247849706772734051c26f04e6169a006c7e906760032032c227043e08941809080801b00e43b6877701460034032433b8eee531215bc301056d0ca626383ed20b10c16aff802e86030854aa58894856f0884114907885630fcc3cb427f84420bdc37d421d85ea1bea100ca1902e1042e02480451bc5040e081903304463ffa081c2210452401a047c2332ea656da00cc0191e7e0be47b4403b904e3a941798e9e80330bd417b8f40802f391c0ce8de6800f08546998294800b001400b803b0a7e1224a4b84f304fd001600c803b0cbe040c21e821d003200ec002811f05de11a404781c1030605dc1d283ab27860c1c35193f90b42080444a83a7000e3b4c86580ef11ae5342003c11f043a006400282ef060a001c76a8d711d0e3b2c76d8033008e04e40854007843a225400c800505de11a46918781000e0fe409f88811a6e3d9a003c21d003200ec00290cd000e43d2047c751023e005c10e8019007614fc2a1800505de11a432f808f02fa344c13f833f07420ac434e869b0e821b8c18793f9076216840fa833b18aa0f0c59c85cd1d0e3b3c75e8321176d0ac604b871b009a0ca213fc11f0d8a241c15b408f8ea2047c38d804d030e0354047877b01ba0f1c1a08083056255c448683b1041226949fc827f06010ac608f869d0d360c3c9fc810503d60ac2257c65f0917321c62a43c796a655c21e2c3c51f9a06cc7884017802e0f1c244c3ab1695040e2a1811f091631bc3ad810327f10f1e01d801702ee060c10e8019000a047c36184690cbe0e941d593c3060e1a8c9fc8c0f0b42080444a80c1074e0f1467d8dd2878b06b40d38f5c818301740608d16802f197c21e8016824f3794491819d0e9238da00bc11f0032005ca4186c3094e115435193c3068204ac002821d17420bbc23483a10f420f143b583c30f52163c71e4017803200ec2a1811f0cbe005c637875b02074f0c18385a12dcd005e081811f030e0874074865f0ea2005c09383af293e0d043e684ae824f0e841cc942c802f1d4438d8103023e061c10e803b091200145d080190a7e1b0c17784690cbe167c1d7949f068213cc3e681f5078a005c3a081270d49005e1508d0d06a20f0c00b412781d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eec2198b948f53343c7af47a19ed243ec190909a8ed323fc21988f486fb558c17640c181820df2377cf79226a06d472846939136001c3a88692837b27ac0de89fc8d274e7434986c10ddd1c367f29151035e396a377c4551a7506f61578a0313f206f450046678cce27ac1bb83711545199e1578a1b0bf30dcc1c38a5f14ce153c8a845e194de0dcc51145bd9da6435486582f513d1130e06c865f09e61dbc96c8d0d0cce122c2e690d306e20dcc5354201805e26941de4007800e080426195912b4615d429f818a886f14dc62543a78e0e56e219dc6c12b6d0b363e589748403001c07980070ea21a4c4448491090634ec9e640618402018477682f7210908ee4e483ae8403018417a82f31d6d037e0d281a31cb50366315862d146d023e358978480c341f477082f921f9002e0258049008a38c2003c0050ea2002c003815904d5001e00580070ea21c6c002865f04021d243a0874501be036424c848702a6018411d83af0466023c35283f7059a4daa11dc3db2a7e172411d4329a6d61a9206cc65f000a1c6c3a88007001608043a4874101be036429f849109060ebc119808f0d4a10442fc936b2ce6272427d857484030e9c0a98499040200142f0800b0cbe1d443f3832906761694aa486130c321d2c372850b010256dc01283af0cbe4a5421b459f8e1a173462843a784021f9c2f0800b000e1d443778191075e124432f8005065208ccadb8191004a00a49e0853f02e10ca6208929084cf1b043f389d509521d2c22a86132976169211dd32908220e9a100c00b000a080424c8487022a1d0c38d86a5072e1f2a100c743000e1c6c0028397040103660038190801b5a4c992400b800a002c006848f01b10036002800b000e003406cd4a52c19003624b819080170ca43a4865f0ed2003400383290e8216f424c84970ea2054c3a4865f2c1a4eb42cf8411075e48f411d800b01b21e6c7bc8df11b023d0c13391ee8f3706740cd8e5a801b001c19485bd092e124c0c6879b0ea2054c0308469209600342cfc0070b7a124c0c6815d0ea20ca40a98061092e045424384990e8a1d043a4871b000a197cb0693ad0e6216b42cf85cb0822185c31483af077a0ab491e96730016172433381d9277a00ba006d04d1b1a40b479a87a10019199e3b792d30cce0dc41b98a368f4340b411090028b7b0ca43a287410e92001c3a8871b0cbe06440c38491091e0ebc3d08411247a04049d685ad0c321ea425f85bd05525ac421b47a98322123c24885ad0c2e120c8ee96730e36061c00285c9077a0764017816704011e860c8848f2c191e6e05f93251a211e4e0258d0a8f13356474181371d491e163c2819703263d723c2cfcd033a3c42333c76f25a6343416e8643048e199c540835a8edf2cac2198b228c0f331473f81a50c0d1db610a821111290ade03282b6801b04dc0064769aaf60eba39fc0272d391c369698b2b0d5a1bd442e8857106a1d84b4095df19cd1bf673f819f1bf11bee0ce8fa68ddf001c3778493030d1bbe003818c8653001c32f87510652037c330c7e70d8258342d694bb0c264ee2303c19f1f150ca6003800506521d0c360871b072e080424381152a9a1a92100c6c103220804a5b43298e861b0400387510e3600142f0960d0b5a104430b8619072e181c28581530322061c100848303ba0ca2303c6c10e3611544ba8a1904021e6c08a818d2bc605c2100c6c10322061c29f81010401178600380df892e123c0c840078ea2001406f8159000e09ae11a834c839f38ac2f08f3c80c3100c98d400781be001c0e780ab00c2263cb06406181be197c3a880610e8a1d04003826b2c1917a6040834c8bc306cc824459f8d82583490695b8839f037c0308751000a073c0bc817d2d2627320e7c77b039d09ae0ac870d2b7212fc2e440df80c21d24003826b075e1d44002865f0b3e0afc36080de8b3f05e40be8e45075d149eab8805c8a1312a422b857484d7525c13544c7898e44147c1831d2161131e2638f6d06323d42263c31b0642427a244c31b06424282218c31b0642402a186c5372f5509ae03081cf8e920176186805c81bf037c11880250152583c971935f039e16aa118d691165a4eb2030c00700c205e40be83c713aa09ac3a5861f234208c21e3c69713b9010602088250336068c7ce426b80c205f40038179072e08c644981e388b6115cbad406180c20e8424440618e9a001c3a8865f00c206140a984c7075e2d4c1e3839703c6038496a41e3800a2d5c1358edf196e08c41da8141044a198c218841109e602ac652810b03c6161c2c68ff889e719849698d0d055e28dcbac89fa898f0e8c244d497091112167058df1035639d221cd2eb07c10186002871b0316124424184c7075e1d0c1cb92eb0e8e197c3a68751078e10e405480ab191214fc003846916ae106c2798411090a13ecac78ca513065044085821504d60a5476f8cb70bc201841da44f38e36526a263c3a308720afcab88489861a2d5a21cc0050e36062c24884830cbe1d440038c8908720ebc3a1839725d61dec2348b57052a122427b958f07c2477450c80ad00f24dac2d595bb02163b7c65b82310bc209ac1da822500c3223403044898e360aa40568a190d49121638d94bb23ba4ac420d93ad04db09b49ec443987465a443f38027004a583c21c84f70dca0f84ac74439a976) (ReplayFast.packedGroup 6 0x406a428c85115a22b5c29b8ace92474bac1e748d78e0e570a45fc6912e4122c63549784860331544968cb080cb0c0403248af9b160984800489b9136155c2a68abe91372bb42a58aca911b3e547d585b11ead222618d83191ea9214642885350a762baa428cae30a722bca423c2871b3921064798ce4904f35d4aeb8dda904b492c92683e29013050409a8f728fd74544b7990e28f9b184c30c82a28f5341b4812866320bd1e7e3cf80d1019e43b23cfd02501a6417a3c9c0d1018639d23c4c0cf018639023b4ced91e1a198c780470da1b245043319134896f1b4c39a926b096d1bf6a79821305ca0c22377c7cb05da076c13b469386c20e72333c7030eb5198693795aa8c7b07cc8e744978c7a125c0cc819f1e4118f67dd8f39035641a22fcc0db2689168e2d1916a8bc707b42d643c187825ab22dec84112465a0c7b245a3884639ca2cfcd79061d145e36081010a130ca40f680a289e7074c2d1862688cf58e423343b7876e119a0c4c0e9112d00660c48018897f0d0c1844413897e13cc0ca841289e7382c0c98df08903120478e8e0b03663f92240c4f3090237c2279c1ad034e3e0a1dace1f076a06540c98dec89ab4d3c261c4c3032a064c6f244c39c2e069c79444bf9e6a388c0d38fb884ab095499688b125dd12060d48e5a86cb17b4041422d845a12041b290e0892f3fe40c98fa6892703b483b4267a9a6099a242cf390366389a236d01b03523eb21fbc00705990f0666286fc874f0244056437d8a3e15121b2c28b21290bde6bc9200859b1d4428242b78d9a1b3c3658ba6854f525c02e41eb83d600ba14ac0470f2509569968f20844758f439f4065856e0194839822321a108f60ac834c846f0204a5c422d8a2e12020dec1412435049e11693308183185c9e940a78c265da2051c9a50985024e14a8788802b0914ab74007800e0eac00381570382001432f86930146115427c84f70126150c29f84930922123c0c18177181e0eb41d281cb002a32943c582372a7209d4309861924ea0a8c05380bb00c212fc3e64015aa9208f41e084f908aa138c002960d2a7e4cac4ba86130c32286415180b7002a1f3426381bd0181024e00383a5000e024c0b984970932028c27b84f90d26055c0e084e3000a197c09385cb0e620eb40e592d5194a1e2c11b85e32a72198430986190c52151c93a82a3017618f415384c70cca211c3b1859716122dbc5dd86d91525049e0518007012605cc08a849709320014093823da4ea1864995412788aa0b34b06409381461b9427b84f908aa1a4c00381570e36197c1d683a50e9a072cbb58445012632941fb8237042a0bdc3608975095208f42ce818f04aa57fc093836526ad0c36360972e85ef072c3a6800508d2243413a80bb02ea466c15384c700c20e9c26a42a78cbe3434245876f25a60e1c36c87ab066211b486440938cbe001c05184f702ae1a4c27c81cb074a1114bb5874d075a11540e0871b000a0bdc1e08485061a063ca4b87cd012654fc26382a10182167c0dec0050379024e32f81cb088a0014030837d015a009404982130cb60a9a186c65f088a055c0e084e3000a11a40ba9325061a54fc44a84c70542142406084f3037b03644f382af142e06f4bac8a0e861b01841be8051010608542848979141628145018a01061a2822284c7a90b7912fe4bc81bc890b0bdc00380a303961d341d283ad0e36121425f818f0a12167e93a86190c3e4632284c007014613e41d682f7000a1214a9f83a50e9a072c25f818f292e0f042718014897f0014a9f83c109f211540ae9325097e13ce0b38163278207e403584c38d825cbc01744bf8542130a00ac2a10cbe0364245876f25a6343400a97592e191216051800702ae1a4c27c84f7074a0f0417b84bf090a0da493a86970c32169a242c0a3000e055c34984f909ee0e9417b83c1097e063ca4b81cb0e9a0eb438d84850cb6553c8c644bf83960e943a683ad000a4c9425f93c12bda084c11f80830ed2197c245876f1a1a0ffc19886ad2ca226ca25fd32509e50f0625f83c089e75dac39f86e50e360f84ac78745090a553c24ac6c126ad121600280a78ede4b4c2798d0d014e0e1c10b8ece85ef001c05183ad074a0bda093c71b024e5a343a28626874f27a47b68e49034e3f621bec23f098e22fc04142f7839613dc0ab800505ee466c19484550d8207cc0f6837d12e90ca636094c685ef00140ba827505ee18dc97d42f781c61b9438d84950f3e04043e540a38ea2028a133d67f041503067bc8e510366449a053d075218e0bdc76640a38146001c15483a5075a2b649ad8081017602e432d80250132557a051c00702ae1d341d283ad15b24d6c2048403010201b4ace87eb074e1a4c0e08005014e060424c8487022a05fc0b980c1074e138c051871b0422099c263960d26564dac30b86a52b561d042428329226a43b44f38667055e06f2194c1b90e19099e00a960d0d8e0ca2060d3bd278249d43128200814f1d3456c935b08120204ace871b09c6001423482670a7e1244241818302ee15d405382112c1a4dac35283690d8e005426380c10dde279c15789f70bf2283a00ac0d90cbe122c68684f3002a167c2e684331839099e56c84090cbe1b0428482668fd71d440038157074e2b6420480e28fd32ccc594853716551f367e78d211c7512fe25f87e68f57)) (q (ReplayFast.packedGroup 6 0x22a4070810d03220c0ead18982821b000c16588a901c20644420824b259a14c408f830302ce331cad1857304c6176cae4810c8bb70e8c1ca85f90b7915ce6c7858b1b8d0c0e68b8bd906e22cca149ca410ebd000e12580031a85043668a8d2119f1000e21e824b1a860b3c681824b05260b2c08692cd2ba2000a086c19101ea0c0a001c673059e197c12e817918f2461c87b9069230a459c78482270286033c1fe803908ee0af495b87b300061e0c08642cb849615ca149cd0304964b3431985770cd60a4c8fb9279260e260a149c24b0aee21043398d03259a0b3c32f825d281a0a4c69e9121230e43dc83491852f8208941fe85da85270b2c5f9829306e62fe2681c24b1a06350a693c1791a4e20f4251840b29c9351e34d84a09a0710f41258d031a8715cc4544d0384960b3c3198d29049a09ec0bc8d029a7b44848c386f3230934a631982cf1a512fce5f982cb06e60a4a694c6c11a5234de0f184a49a6701e421f4d039a060642694c17901ea09ec12781709a3f1abc2944d159a3e3452377c6ef0d49347668e8d289a5b115c41e430b861655e2551cad118cd247e36f891e8497092c5514d29a7fa2e0a68ec39117052ce659c838b0b1328841bb8b1c891b123468e85890b164102693c1790156056c0414d2387e245a2690cc0d0b1606740d08df28497092c21e4d1f9a3e16142be90449a3f45542c0904295133e9c19090c2860706441818274821f043c5444cd5af7e31b2070c0e1074d2b7e09b8f36959b2b3427684e515bd2b3656a84e91599270697194b4849734c412545d184a60e5495c41dbadf6096c0ed83088a531b2427685d08803101c20083bc83cf079c184424b84962a8a246cd1d229a1634821424b891a092c0c6871d19aa562431982cf0cd62704294938d1b2514a60c5812101f23412125c75904962a8a135c2090549092e125816902ca123438e857b2b1258f466a819129da0482125c24b154503a605580e8849714a416786330af65624719938d049609ac13b452995460b3c33583af0c6605a40b2857b1c66092c8fe8277260e479c2944d09add653e25f0cbd918d202c45c3448d891a19dc551c57b115112362468d0a8a530a941ce448d82ca539c68484570eae1c743ac857b13ce14a44548e330c2e189430e93072b1619ccac4819102562a8c152954d04121ba4246932a9547115c29488a9108220dc98389831a2e2a8c5f083a1208e162c8ab4d1da2aa453c2c7904495470e2c5514d1b8d52517a551c3931545345e68b8b1106ee286a68bc37306ea27ea687c6c929c61bda684c2cf0af6115c294852b115203040bc8d03aba2128a454c8a91a0533ee67d8d08908321046874d15a08e455c2c5915a86af0b741ab43478d6e4dc21a2c3470689343e89c903b0b0a44fa684d1392076163c8994d039a06343c2c2858722f1340e83190690b064172454cd0911512106681884099ab19ac66a4cfb99f6162c2c691309a27092c0174d0fa2fe163c8c24d0b88ae34162bd852a9153341445490649a1315f42c0857f20b534162c5858d22f5335633780e1231923ce27295d8859723cc1658cd49a0715f42c0903899f740e42c49036908340f42c5913a8597152442041eba792047c8da86a308b611640c8830f012207aa08ec117023a00bc165938c97332e646044cf99c5206cc79d4cab8cd632aa676c0b106a632ea673c5870b1a456a66fc557274a23f266ecbcf01622df25cccb9919e12ee66778c0701622ee2423c847050a0a246af4847908e359266bccd7050a0a246fe4cd79c0a0a1c7e24cc597760cc45b14cb78a9a14d42269308995719bc3134c89835a06cc790430581ce1cfc07d830499072ab429b8ab698ff3c4c700819b1f5d31ce0af8cda982733c45b28c1314d1311e6048a1f2aa22f8a1aac73910ee469c3b08c4718e623441aa8a0298e72d8ca7b8a66988f33b46044c1d8822103433c4c138d5218bc16e8767848a1d9a607cb670a6e2d62606cc0d033a066c72f4c0d9f0e06846fa4c039f3a06748a84bb7819e03246d44ba7844e08948924ba18d921ab4b1383312a512e660588bba97175ecc6574b478d5a1aac5a342d1a55e57c2165c2cb05a2020a5abc54f0ab2320a457c8af20351c8e39687230e552d4e38986d1268e4a6a406c53510190d161a2808296a311349739706969f4df440d4b4b8b261d8c5c94b3987163032576c53f0cc12b4662c84331849260eb4589831f4e066c73e4acf8c5657d444e498f835e38721e2c3c5131d2b2e0588a9295373994ac74a8194d6388479981a71f6d29ae5358e0903363c6a535c195032637ba1d8c9f916ae33740cf83b0901b152c406448f891e5c8a511cc8f19e223ac5794a059fe6065c8a846fdabfa5a3a09dd3cb0df9021609d808493fb14d45c549f982ba32da4f4c38527d5279e2ad8c7e93bb14dc93e462d8c5a458a4ecc62b13d924ee10c893a861b11641864969827625a23cec90520ad18f62fb863c899b00a42664037806e1e72323c6e72c2116ce32385b288831aac22049d38a9e335a138c6b104e126ce3738ee2935f1b0c734499b8d1e59da35ec71f0d79263e71b8de5035237fa01ed73d007a37940ce8e1686af0e2c1ab498787260e2c5444983833e068c6fa489b91365cb24bfd61920d125e6b96855b1731256e4ad90e286af36641ab495bad46) (q (ReplayFast.packedGroup 6 0x1d7e351897c85130a2414590968bc70e0489545dba80a1d7c67f40c98bc60324823457d86063ecc0db8f0e8497176c2be824a810f021cbec4a2392d21f2475749af806a4ec448c497d99d20dba292c5250a5d249611a81f8923f04ac61384ed187d24064808e5f1f0e069c7f449019912383c0d48df490ff59f49fb47678ece21fc7c281a71cb921fe0d481ad1be51c963928539035237da37dd0ed1fe644d46e18f010df6445a428c2250f611e66112897c8eeb032c11280888be717cc2f8808286bf534c1af8259020a00ba3b3ce0d1fce06cc78f4725835a14e2044c2630eea022237dc91928da02222fac04b008a39ba2f1c0c917e514e67308feb034e3e22125c24b21ed04fe09c813f028a3a22258c3ef07fa452a250ce79032a3fda24bc049008a38d21acc359032e5e521accfeb03423842064c0c906b11196163805e86b3003c79181a51e2d0d5e3158c5286ab186430f8678860706ac0d88f2e83c72cb413780252c1d04ae27484e5186103260cb81931f1102860ca81931bd101066508dda80071cc40f180031a6231e2001c1e30af6000c1b5818b031a568cab883b08007078c2bd8003008246148348143025605e4ad18dcb1f4e03240e38795258602841ca819d22b502868348dcb0192568c7d3913f01422944181826300be43da050cdcb04ba028404393331cf90c061269376825741a4095839522b64f8437d412b832255c493c89828083078c69880410256047c966412b83c60104ad18d310af6000c0958300866f363c64e8d6886035f0c3f48a2f18ae0ddc81e8f7d033a44ac1ca962b155d0b2e7308f890336411a095c1e3008205e414f8d31259a046c095429f8e3e0afc149c0c1014e4f9a095c15d00062abc00197c30726078c12693770eb61adca28887b10f221f43fb88050f2204ac250844918722dfc60d8c4512024f3a095c637079a272413d404183c634c42bd812b0082064493c92cd0dfa4a249c295708257078c0b38d310af6000c17193f112120a7c8d8979b2f6604ac4288cb119362e741c9812507423e22095ccfd279101060f18d310af6000c180804129b204ac6668cf105260e549f08bbb072249ea149c00329b204ac6578cf1199a1b4c66d815d10a24fbca2a412b86ee2d5429c8b428083000c0f18301032215ec94493852ae2059c25196012512058c69883a72f861fa4b488aaf00f201dc1c9812b0b7a0104149835506c60b2c41e89a5284e08440ee85a107425392165cc550eb6197cb4980931dbe331419b82f506ee0b2c7584355924a288c1bb8a3e852716f43af829318a61d6c33185df07810c060c881e302ce058c6989279259a128ca56928906021adc037870f0bee349a180d2cd0eb658c42d0850883c7000c60681e283d7365c90041e38af607ac81e81e31fc20d5c0c541eb83c6062c2bd83550af6078c0f5800314ce46d418094d917f60dd46788cdb199a27a45dd43018a5a516429541eb83c6062c2bd81eb06023f8481e8357ab46064c7be41eb800615ec0f181eb031646d496683548603078c0c5857b06020d56ad184968603000c2bd81e303d62f443f4837318e60d520f5c18d031614b4295959f08ca07ac66389ae83d7487c5fc41e3860231e40f581e3060215ec0018357259a44fc2588ca686af1b0c08f8d3683d7000c0f183010af631e4533913f2f862f443f482dd17a205741c5835910fd078e180857b0006078c0f58c79259a46141ab84b18686241c2fa975a86af315465897b317161c94a438c9a83c70c0463c857b0006078c966913f230a1e642f185f52eb63c2407d84771f4e459c25895b322e9078e1808c7902ba15ec0018d2903c644fc62997c317a20d5c3f441e382ba34a41aa85f50eb6078c41e45f581ea4d2c1814355af862f443f482dd07160dcc43f430186aa000c0ae83010af6539c52383432c7a05a47198d7903de0c221aac00306aa0c042bd815d14ce10f4606913525b22cac62b8a2f05ba4f7c35887668bc733345fa837316990c06001857b06aa247c001857b060258f471986b503da178c2fa91ce923f4c8430b8625087a30343ad8d2d068e47240bc827b2d560afc99394f318160e74798891f216a2e3c56081ff1915295e96c8b2b06e6315a1aac00306aa295a523cc1318aa32c4a7e8caf17da47fc5234c1398aa32c4a7e856d1935295e3ac830086ab05742bd800314ae539c606875906aa3152606cc7b199e15ac648435594ce304c5338355188d295e99082cf14ae38ca242cc0d090a5c52343c6b10d0d178e31b85e29a072f4462c80b116fd302633883ae97f72fec604853917d9302e953947f1815304e6098c0a86ab0e2c1aa487f99b621fc6664a679a06299c1bb92dc9a072d8c58d83751405299e53383711811331e1a18300994f5ecc5c58bed06ea291a1aac6c906a91e666578bed06e62d0a165d7e9019e1e62001c2cb1152000c3ab843c908304e442047258e4a329a420c1451e5504d60a081351edd000e42080032b46062a2fccd190bf235225fcd49707612106001818d292e21025f9cfbd03523cea420c00305960ec22fcc58f1a9d15ce7d083212181092e879858b2049043612f80e19c5a3d140cd90048007000c16588a901c20644086824b02ce5724181424b8596000c45480e1032203d4125934b0ae5176e87b90f10b0a408a2b9c2cb0006) (ReplayFast.packedGroup 6 0x1f64b648c3a90772dec61c8b2d07221b545e6929f10760daa238cb7b18722aac1c6847118862cb436a8bcd172e24bc0b5857b1d812e5e61c8c4118862aac40c8b270ab658ac5158b9707460e9412686b1186e15dca48978d02ba18a499e827b25fe55c44fc4b97a3364a7441dc15d292230da238cb7b15560e346208819164e1ac461c8753187a18ac2388bcd072e1d4461f83312ca230ec3ec886b234a1dcc5158537253a30da40cc83b18861d4441d8c43103230fc41d8c431872001448f8c17072e2e5a60bcc411872309c29d97ab18761aa43f38547232a305a41dcc4118723564555960510ee1d8441d8c3f1aaa309c29d86af2932508461e91611455355661c91911aa920ee61c8d591556581443b876124be21e43ff83930ab61b24354883b184e2cb45e686c506561be427194e7186e14dc92b942102ba58dc515483b8d5214ec66994210b9620ea6accc3927e235565968bcc9aa714dc4074c13889a1534609409ba72a026a596cb7b165a1d546208d55184e4a946a98b269aaf52549e892929aab14ec6aa4d53800a354a6aacd550eaa31026aac3850d5e21646a9c759187909560c6818b2ae203cc12a4d4f8dc21adc22a86a499a71b244058cd3258d1fe62e687f8900f20543b188072ace164c0c9928e9a9731242198c188fa71b4c3e9855f089e48c2689c24f1a2535260bd83b09a871aa4a894aa5ad22061a117c22f221d263e0838908821f2a9408740c9a70e477a007c0c9131e003a670c24d267a05f4ba74bb3976633841a98c00972f2e5c5e64d3d8c6647da548c393152134de3178a2c9a531ad42ef86372d71349e5bc80b11795348636794669a331b844f096d4997f159c65f4d178c7e32fa528ca5114352e565ca8c6299ff1154b844cfd8c5e28e2676c56512512d4e2b18b5299d30864ab547af8f5e55e266dc2af051d2d065af87730d5e2d02668c12f025a008c03b80b890d319544344ccfa81a07dc3848306999b21c426e4cc78722549a662c1a11ed532c67238e2f063a37aa548c391152132be5c180b117a9324609292791e75300e31f90d711392e7ea88949280830104b434b95973e33b45f74987930e38940d1819f1be5261e9db906481bf0f042de8c910cc6037c601457d8e66261a181c2272ab9003e06483030afa003c78b4b3d972a2cf41988c92931f06942be4359931e0d640d881a5037237ea1acc98f06b23ef40d68e28931f32bc658898f1f6532c60cc81a31c0932be1ac90468497138c125472582ba1c92292c52525152d4629a8b5097030b6c5c048eda5fe23b2656d3512dd10c0e0cc8302994f15549eb489b8d92226a04ac0952d19094632c8250968f1aa45a342078cb2081a64ec5352429180e301973485731a8c15c4b81871e507205ac2f50169181601a8b808c0718143014c8399062aba33dc62f0cf502260658088935f04f44d743eb81ca10343ac8444876b1d442bd414580da019c21f403987d6135463f83b5044a051401c82ba993714140014bf5a44e017201bc261006d2a8622b93a3183529ae3548bf487eb2a845c1421b8452086c110907087d70ed41fa83eb14d6414a0a2c141028912964d284a4992b1c748f44c91951e198c0e7409b8136189a3c2c6312c8d051609b81451e6d11b63c2846d1e5131fe63f8c911c32069c7954c91832a064c6f34c8ba0560c748064c8989d22fea2e7ce630b9e41222f4c07f0bd1320678a819b1c0513166318cd109892f867278f77034e3f7a56fcbe118d908161fd83f90409210627d815a826b210409a8adf205d31ee11b823c8ca7194c2bc4bc38c4609ea49dc4552b1e3dec26d489b8d9e2f0a3d0cc7b0f423ddc18e90a68f671a5c22a96e3241d1e8e52e82af15d1080e10c82871276080c3d187b2899f44fc729889a899736dc86f82612111101626784cb080931ee3d0831b06323d2a444c4550951122624488891ee1288e36486d5144521d622e84d909b61b9c43a43219d123afc1908edc98ef1a8c26e4c4788aa13725e1c6cb17852fce10f8225043241ba4b4d485188e2fca09cc9690271293e26c8053149d2fae348869509b5262e784898b23092efe01383e094471b445df44c5a9fa32b225ec4c50979168e2d1841d084239b23e4c583204104e63e48a2302723a0a042c085271e31da420c14310812d0e5a18bea95371b9c54d4c77a05e04f40a08eae86cb0d94b384c73a9e648749214b1b806a00e477c43658bd60d92584cc5516ca2c240588b1a807700ec795418983120eba377c0f70ddd10e610b8eb505e63b72202c4050871311e2c28583206d306e22b84a496a72d4c98a4c13a6fa4be25fdcc17086630f25fcc4e919012fd62e68b5f24a227625f9d1350b1e40f237ac5910dea10b42e5945691ef113c2a488f697db1ab464047fb8ffe1fea5c5c6d317152eee3548b5e87770eecad34ba9a8f251cc51a4b9d8cb25ba25c5c6d517152d4e40a887d22912946b258a348bdb0f44528426b8b322d4a128c25104d5081e10385ed2ce12e5eb6c8c26971f1aa437a4b8b8d922ea25aac42d2c252d3663596f918692d0e64a8b9718ed2cb661f80b116f5294632c82090b91291e0fb97b0947f0e3c412409f8772027a3ecc2db0fb10efe2e69728822f484467496d4820b045c0824155877e05524bec5cb273d213636d82df1099077612b82e903b9)))) (q (q (ReplayFast.packedGroup 6 0xc41d8801b122a05ac4ac854f11ea0d9c45981ff1c6a1bc47ab401b809e013402983b112ba59cc4b0806900a2007400d806d069e05c448289550aaa23d40928c91111a3e742c789870e0e142a018d67312c201a40338051009a01ac03683a5075a1d443a982a112ce1e2c4b188f511661aa4018415584d6055420f967300a601342ac84431cde39d4219875313420f544e14443809a014c02788c3033606cc45683a51e61107e029804d009e267448289910ad6230c09288fe82ab09ac0348053009e01b40aa854b0aba264437287712b1e1d44286415584d659cc2d8806900a6013449b84430e9e57640aa8433000e45b440688d712ee107c61e4155af3e01a4029804f00da264c4e886e52b1e143446b897b0d5e24a45a8862902a91d3e135844300a6013c27184d908e1110e49b804d00a6013c46184ad088610cc1fb88b522d9110e49b893f00a601343a7979f2bb213a44a1426b924e09ac22188ab129d110e4a785b104d6110c4938471117207040f0877109c6158c299926111c6232449b8cdf1285238e3b8806900a6014403688e2917309ac2d889270886158c034805300a201b43b881e10a66498445c88e38a1a235c370960b2cae11249c186d50da2240a45cc533009a013c3258415119224dc4a189f92531110e49388b9130a278c4de84430daa242a45cc04d009e249c4f18563003a006c00f88fb132e1dc454d88c909c6272c4ed875b2536242c43c80b10ffe24845f685d111c622e436283a111d523ee4f188aba3c211de29981e084d716c413589ad12a2249c4c289bd08ee0782135c26b115523ce1c59270915724ac4a8893284d7249c0348053009a01b423486af126e14ec2d18477136225c42ab826b131a141c479426b80d2014c02887710dc2235c38596572c1630f4224899f04d6107c47d90b9062a444a23bc46900d2008403683cf08ee1dc4455850c88ef11dc2ab8551133111de036806908d2141c029804d009e11dc0c08d4892db02c447849518a7e07822d8c7550eae1d342d8896d12ba258c4b386c90ab65ddc43c87ef0ffe585435d97490c6a256464e89508b6316c449b87552e9225c22d8c9bf13ae1d544ef96152e9226c48de8988883f014402685b11c6a107c85e4c3d80a601348bb8e7f083e460a4d0c993120a26824b8c053009e01a4036850d09b201342ab95d9187a26042748970987b166c27289949503014c026804f150100c62e68051009e07fcb2880311eb130ee9b0872c90e315c4372871d09f21adc42d92df110a535c30588710a7e0d1a445c641111530e636093c4986f117438e86e123bd168e2d197ac982f0634b2d81908497092c87890f30b024082600c9092df91f262c387c891ef1b0c6bc86a48db71b6c29b88f697d753849a18bec979b000c0b98d2c91d702f44754bb98aaa46da547c54f2331193e059864f27d233a4148484393ee0dd4586479b89b22fac22a96ef26b10ac6547879b056115f603d807f0102210a087c57d021d2e5e7f68b7b9f16069c7314b2da03638dc0ca8fcc964f4af4a014aed9fae3dac0d38e4694bf32e426493cc897f0b8c25f4a4b8b96138c9c54a2b921205cc9ff4a1d8d22351a504c2f52b8a48124f9c4870d490d3636182350d6a0d320a4c14925c111d623a83c2837b0b5c27681bc9187230c6fb496f8b1e447249dc5870b0a445248ec2eb02c64cf2430c6d52f1911de4308efd08ee576242fc16b15d907468ea81d124425ba2421c1291275210608d88408de3066ca0444b5864a1bc425a4839824a34823edc54f0a6e0b7c12387da903f28240028a4a8fb7471433f854f0a6e057c8cc929710ca1f6c39388150bfe4a8a3c7c15f0aca10543c748078d524c723f6c7ed12de0ddc1b98a1c8fdb300452f837116b51dc602792fc8c174cfcb73455fa156004a2a1c751144912ae37096c2862f00145dc412b8a8612ac09581938e9a30d2095c4710a862894095865f0a82064c625848b101a30820c9c543144a150423881930aa2152460c419388e2150c51285410a6612ac0c992670d9a112c38a86bb0c6a326440885110c161dc42af91bb13e60c5ca1587fc8abf21543f69470832711c42a18a25025615042998b7d0d9a201c42f844b0d7618d464c89f31022207c3fe85130b261fb40c9927289571d54238855f108612acba48c30895720e43ab80b117aa30bc2558c530c3213a492c8ba1165d20e641c84e9145520e63698a2b0aa620e443c88052c2a5d2448e8c2894575d245124843ae922de22afc8430abe58545be455f9086157c3ab8b828abf11c42af875510862e143698a2b10fa201ca7e48438eaa11c4421918b0eae318a555cbd5127e12cc6244a2ba32e53f2421c47108d21d54421812b1449210e238863f1085201e2728535100d274e0ae89fc925f215cb94483b8d521b24b9847d5872a0a7ca4b847c88e311c43a684710faa1d5c61e47d59872310c2ad84710eaa30fcbbb88792c2a30dc3ff87ef0d921aec31a9749193a309a273c55b07160dcc27388d110ca21dc3ea48198a6e274a238cc4116f611c441d8c4310320e0c5e6929f121b15d41b3481996f611c4620883b18861d4461f86cf10322c9c19882db0d6224bc5e6837311a21f0419181fb121a28ac317974a925f310461c8751187e206459383310d624a7c61b87530a6e30f43b9886b0ffe) (ReplayFast.packedGroup 6 0x18ac1598b2505fa2f2c358839316f2234c42c42b38c8e0acc61885290e7230cc31685cb050218fc1dd8bcb071219ec34643bb8d861b7c1a1870f0e3e0b8c25f96d529e6171c25e83ba856714a431685cb056650345148b79071e49b443d87ad28ca3052159c62d0a521ce461986a90ba61754364862b0b96191c31f8b25072622d4aa98a2910f621e441a87bd0f862de469082db06620c8c0fd82b3298e5b3c34895b30b8d0ace29481df05fe220460a82b3086a19a239cc7390026203239cc62d0b9614a43aa8c310c6a1aec323948f0a6630ac414891f235a3052316cb790c5a2f2c32380b118621d5439c8c328d1b291c514462d8d1a14a45bc926d10f620d431690ab14511ce6294862b0dbe1b541c78825055e34a4514468d8a522c945bc88ef24da30c443b87550ec230cc3b995df0a66233c5e546478c8e2f2c294868d186618ac6168739164a1ac45bc838f11a649a239ccc2d0a52191c5e5863f215628a412182af16f207fc1c7923724d9191e294868d186618ac31f838905fa19ec5928a2913de191c616468d985a14a43aa8c310b9a191e9cf8b788a535d74180c3010eb230ba180cc312de230d46938c2b0c8e30b46198c310a525bc461a855b253621dc3b088790f861aa4365830118524b3446d919d28421124346815d14524cf41b5869d16f22aa42bc85b686031aa43238c2d185e117439c8a2906022de4a4b85d115524e7c5c097888e734694a10969b164914a66158c31185e309c48f88cd0aaa1aa43238c2d14b24a6c614887910ee1ffc3b0852917961ce451494210a66146a39cd0ab16f22fb45924647985e1ce4615875918621d4c61a86c911922c9446a8aa90bba191c60a48d58eb230c416387571866139c5e58253072a2de494682db06620e44b1381fb10f21f0c96248d38a66233e28d92cc919323343ac8c31164a30ac48f8ba116f11ce661787390eae30ca39cc75918621ce45e587530a5230d239cc8c90eb230c439c88cd8ea630d239cc6e70d860b8cb618c292daa112420986c90ace503c908815d06fe1ce443b925f2dae1462464c753186a232461387591862233434d8b7901622f2c467862f2da5233e0588bcb072215b436686a92d3650ba466c6c311c123266138c290ac21c843ac8c2b0a0a4b342ba8545123e4612461c557182922f6b9b868d117920364068bca917b0e2c9f9480d8eaa30c4294c0b116f1110e9408463101a110c294474f84921d3a45cc3ab074a28aa433c55910cd22d635686c91a711f165db90250196363a3d4c58f0b061ea21fcc3f907fa45ba27ac61f0c32036c8ec414d829a1f120a8c0f702a1050e0a184f48037006c47b48b380362f32456c01b2139217e00d885e9157006c689489b803634620f5c01b03d5226600d8c9a894b006c252436580360d920c4c01b0311045e00d811686bf006c1af475f80361d7a2f9c01b0be5149600d8524823b006c08e434580360d12001c01b00050c1600d83048cc3006c33045098036142228bc01b0a2d0bde00d82f68b3f006c2cf420180360802051c01b014508ee00d823a8573006c15c4897803647aa448c01b119d223600d894c9107006c5d7480d803651623e4c01b1e091e2e00d95248967006c259468f80361a3a3b8c01b1d811d3e00d899a8b63006c719455d803635e2294c01b1add146e00d8d308a1b006c692447780362bc2221c01b14f510c600d918e883f006c4f044138036273a1ffc01b13910fb600d89c486a3006c4d5433580362692199c01b240d00be00d802e8107006c041426b8036225a0f0c01b126905561a890ea807700ec2188c8a807700ec797414586a243b2036c93b12de445a035c06b22ae163c8a8406b8b0a5c4a034d14f19ce4112033cacd157a4612029d0250f92407a028c43310cd013e63783ae809b06cc7914043833e387201ccb4f0b2100c6357853b0a5100868df8734803f156cb15401b828a006a00ec44f08e1006e018801b003a00e449f801f0e921d4462a80211352259c315854712522604002937316610086b3989c700a60134027857112ce265421983d5228a3e440d98e6a803f253c018872100721d6c00d893f0a8e007c021802111aa55e2010c47710ee1d840108b5f0ee6227435781e10a7e234c48b969f06ea2262021c7210086078200fc01f03c1010e2bb88c90a89007e00f802100d601b42bc857b0a3614fc45e947b079e1c1c38195b70b5500e600e875912850076018801b003a24fc39086eb0eb624dcb39874900d2019c035806d0f160ffc49c804d009e17348a98e7703663e7a00ec01b00721d4c375804303c201a4029801d00da05541b4869d0d4615e42bd853f15b5010e3a98043129d00e601880390035010e4b6891280730e841d183a50ea601440f0804d0032197c375806900a6010c010804f00da0e7414085790a7e147c28683cf00710146029801f009a174402886c72dfe226a028c15503c214cc1bf865f0d52151c135942f051a18bc19982e30af6014427186f911e20cc4466433383c23384448426b83c214cc02680190d52010c0278883137e243c5408c7f09aa104c1f6833306620cd495b88e928421b0c3628909281e21ac4c481070c3213b4b754155af7a0782028c053009e1a7463b40319296006c3a681e10a8215e200dc26b2ce616c40268051009e05544b5896112ba)) (q (ReplayFast.packedGroup 6 0x2e1c55b897318bd132e457858b09951ba637496d4857704f415d4245848a0dd42a7815f23a220641ad88150d0221bc39747db82be153ca3987c7a3a2219494188188f47474c43b91a71726205445e479d870a0b7c36a8d568ecb1aa43fd88788b93192c1ea87d28b871724ada85c28c9342d487182871cc1091e16f82470c9207fc95092250f8e20c40d387648e2f493c10d910a83e31c740f846d78e2e21322eac71d0ba9110e35184428be71b042f9462381021b5a17dc6ad05f5074611581d087f32244b9d43ef87de0fe227ac62309e900e638f80388f33032c3cc411d8c6604721afc36306bd1e2e38a8cb6899b008c266477d9dde11e4896476b8a02140c041473982ce00ba391c18706fa0642390c16b0af11c6639187210e320ddc1b98a0e8e47285c5b98371161912ce25980128e33210c58045f3879a17ccbb3468382921a0a2afca8715fe0ddc4fa432187220e0c590431d81fa553218cc32106323b0c18e8e8a86330c6c18c8e84891312242af46d78d820f34adb960c8d771a5c4dd468386d20bac9da443988723baa31cc1b7037237a2230c129025a118407e89748c6b0a5c913455fa16612247c3831d220d14e62088ca48a235f6cad4434582b20d1428544c98992517203ac26100e912e632f84b889c33bd474d81a91d21136e8958f77036a393a261c76b1d5111ee88481b51c8d116e29c81ab88b606bc0d58dea88b738140da8f1688771c7c605439387260e441c68af487272a4c1c98bbc886b115426d84e109ee0f8208bc397022d0fce588800503250bc69ac8311188d07c622e81f12a11090e1c384150aca057caf486890cfa1a0c345910c81a31584b81403988b60bac3524013ae92064c3aa97b300264fc4ba486c30efa00e43aa86350e62157c29980d1074224240838a131f6221e412186c90b365baa121d3f10efa00e4ba487550e9a18d42af87310a6603441d08a131f6221dc92f887b0f5a242407983a507460dfc31f8243089a27f4288860f156a28d41578cdb015e130a121ca5d15d21e8c12195f30af202bc2de40d1a7e218fc32f93ff01a2284c0ae873510f621e443b87ad100a497ca1c8a9105e22ec45ba8ca70f16330a178c7ff0d86166c8dd96eb0656263a068c6c703c22e2a01cc757086a1a343be87130eaa318c31c86c90d5613b4624844d196e09a429a8b5318264df401c82d9065605043fe885501a201cc23d847f258e0fcc08382f10452480446e843a886b5d2421a468dae92064a323c2af147d18e62b3855b19b118b612c816724e9180e1b5967924e90b46bb9838b05a1175622e97650035174e35886a91662001463143c9ab464f344b293c685fb14dc39142b38ab2465213ed4990a764e6a13cc4b91151044e22585990dae4c1206ec2b303ee0acc9d786390566523c06e818504ea0464089827d11560f241ff40dd8566505415981f70eaa0372095c43316ed03761598639291e0bf409582b3061e1a8c31c83a9295209e413b88ab0682037413a80ab01064bc434e86c30e320f5c90781f189a6137206ec2b301ba0acc31c948f03e2061416482748ad703cc0c342b38abe0aca1edd43903250ace1ed874d19c60f6c3a68bdb0e9a0f6cb7c82b2897f46f461244ad81ee04040c343db8eaa12b45eb84ad097e312c1ed8a250716057c4fe8192895b12b425fc6bb117512b615984ad07b610d42cd82fd0e6214cc8d68c18895b0f6c2568b11089a10d429a9736895b113435586c905fa18fc38983db086a166c8fa8cb70a6a21e4345882085fb0f6c17e84358eaa28921ddd15119ce411a036c06d205e40b42c1903085fb1d5c3a6875518c60bf4633964f15550bf63a682fc86270d4c5c142fd85660bf429a844d18ce5cdc5ea42fd856614d422687550efa318c36482690a9a2e0c355860305b20c4c4e9933c85670f6c0c9c3bb179614a41598c350e9a30cc315875118621aa4615819308e20bf45549759070e2c9421a83a307422de43ed952d185228a43ce81f72d3110d61dd8bcb05fa2aa41c382b3186a1d34619875118621aa4615819308e214a432f8c15087a10cc2ac931d22a215c461443bb856630d43a68c330ea230c43548c2b032611c4294839711a630545358c2d0cae543c98e8c2883270acc61a8529095a064c6198c2b0aaa1d44618891f0d520eec5e588d3232a30521ddc19318660acc61a8751185612b448f85290aaa18ac1fb82fd15525d641c38b2516f212b4092838991da227c7c241938566064a17ec38905fa309a1c4c2b3186a1d4461883990a525cfc3a68c15185230ac4038c3285fb0acc61a874d182a15ac6158529182a0acc61a8751186230cc35484ad07ee0e6432f8433123e10f48a6919511a62f2c1c18b7885670acc55482fd18620e249f88d2687130bf46188b250d5a1b241598aa90a520e245e5839504a64a7c8d08c2916f20b6434e856706620e4441188df10f2172c2e687c3185a5a5c1914389964a0bf461886c90a5218fc1a78271101a30ca17ec75518660bf461588d317960e242738b2485fb1d5461982fd185a1b441dd86b107122c921ddcc2b186614a446185be87131d5461982b3155214a431f93f12ad22f2c514838b0cf50bf62ef82b31552196436f85c304125ba4ad98b79040e1d5461985290c7e1ad4b348d292b6e28a49f893a717950ace29487391866) (q (ReplayFast.packedGroup 6 0x108c8a24277915a09dc43291c32326221c6108bd711e631ac2b8976b242611fc1bf815d16620dcc99a42778e3a221c22a86c11836222491c83cb1842156428d8bd704ee28d43478b312bbe139c6318c6b0dca15c4909976514be145c2ee843484ef2f5c8d2837516622e1413b8c6b097b15c423f428b8a364d9c0b5851d08ed09ee145827a896714dc0af854f151e21945af867f0d02511428942fb88660c2a13bc3852c4646a44114017802e3cac70c81b3205509be52d8a2114a6034638a80d083cf13dc81441538ffe1ef4b94966305f5050eb838142823300940f3811902a60bda105c39508f904be1378832825b04b4097807d005600a410585c283cb09dc07481e501050d6e1ff969083cf020c08c81e680e31cac396867f0d021804038835a89171dac41e447f8dca58f42ea40d185be0e0c068441391a21f0469040d1889e471c068844f2ef10a261448648881f168c116848915190136392845b009a3842203c65b24850f660d081971bfd0d964ad83650372069470b43659c8206848124017802e066c66241af835e38047ed81a31f5d06be0d78e190332392a0d7c195035e40c2170c0f318720f22104c209087a0b8471480c50cee4092170d49705c10cfe36f85c685c3363c066905f0f8a19dc6c780cd087a417a104c20905c20afc3cf42e1818e417c066877b1b1d082682f80cd1b1e55c4063c79320be031c71441458bd601fc03d8659173a0d941ec8209005d03760a2902480275d2400980dd09661ccc681831705c21b243aa81930d56101cb0a833f0f464ab43c544078a661cc218bc39107162daa170c4b30eae0374399801305c20c5c49642e18eae037400982e117aa00140c9859b2c2a2f3c134c53504d10b8606e87570eaa004c36480b1170600140c982e12c2a0cfa134c6ab0d9215343c5844d04d20b649be832b24021ff4b6240dd8e9a03721b6c383107103763ab8c672e92064c0098c592c2a12fc62740138eaa2c643aa801301ba28d2009c0130a821d542598b7106da004c3aa8c550e9a1d5c2ad857b0a7a2264245843d114d0db63aa84b316e21d5c6318c550ab655e443b91a709661d541b68b3129ee2f5a1b6c7550026150422e84b3291e185c297815d170a0db45eb40139f1e1d54203801316e1101e3a6875518d61d54625868d0eaa31545c988152e0e1d5461043419fda3f943318fcc861f0c3c534433f99ba312a0f3c2e503cd0c3e62a8a150162287a180ca6b15290af6575854b15910a2e66b8fc3051637fa12bca9d15962bd211ac42d08d6161c2c18eae82b3281482f40478266011a05fc8b90eae1d4c05f8159000608d4484835f046a54c43a98159017e000c337866b04ae1dc4291918884af1d4c05f857a846b1d4c0ac80bf000619bc339875705c601bc1d0833f24224ffc9e082592e3a0b8c1af8545061e058c09ac4bd005d04661a0833f010503960b98620817f1d4c17180bf24c6484408c81590e3e4fc4970866b0ce619bc1d08cab061253ccb4a962509b233242bc40bf8cee03941d282e30232186412682570d86104c072823504a61d5c1b184f50dce5d1c12c875902b2101c0419601017e06340c3853306be041c079811f10ea151c512837f0d8e10b432f86c305de19cc1d08895026a31fc26a840f06021abc23f833d0f9e1ed415e862f285e31aa207ca25081e11fc5d18ad7149a32d463a8a631979103e57e8cf714de33cc6498a631789101e17180e50c32093412b8d33046b0204207840728521832072c11927fe4b8412984f504ae096420f862502b208d40b58163005e100404180e50af213641d993f90eae4b342a28484846b4ffc171949f02e6246c11a920085130a2471a82851c8112f61e5942888ff166c684411986820464484435f823e15120acc2e308fe46c420682e308fe48040ac830f046a020c361871f2f6a566428584c9097a20a4312825904ae20c41af802f02c64ffa418c3cb077920a6171925324010806312825904ae080223fc1530eb2047cbda4047808e00d498843f1a21e59f2170c44d0a9a14d49be88550ffa1aac2cd835304d24b1c3c5847f04520b7417094d0828718ac20a86410a962764219888b166e109c21285910b2a089c06283f10285108607993c4883b21ac43c937e8363108420e8e58835706ac0db81b90362377a412c25d2a7d18560dc81b71be9168e1f085a28527456c0da8e5e84f7335c7e6422f80f208ba124c24904f618541494821841648848dc480daa0a09340ba83a524e9201e0b587708f333c2417a9120806700cc3cc462182f6000a2c6d65f093227ca2c0c0ed0ff5067eb438ca11b9a067c020457fa4ea4ffc0e944f7ae0240e225dd7b918d90eee1dd84c72b460b1c1d683a30ea615ec25d8c0d07260b2a25dc2d302a6223416383bb098e1d4c2bd83a30752568c27b83ad00d2043c9e08abb007614545c443bb89ee054c1a882d305aa0b1c1678759075a0e8c33687530ce214145128153111a3dec2c686210c4a0eec26084bb0af2220c8c68c16877701a40878685234101a603483bb0afe1604820458d882210240a98f7b0b1a03cc45f97668b1b054c26084bb0af24bc438e95ef02d2006cb5944f782f60eb407983a300b9131e27d84f706a100ee01d84c70b1a1222035c06b208626e482347fba7c60de223dc47b1ed51cbe2388c2318da) (ReplayFast.packedGroup 6 0x15540c486a916d6049421d845b079214cc3a9919517a9116e3a992d9087a3e6221dc3b507ee5b7a1dac43b2dbe062435483b5179e2f4498e8bc8876b06243a98bd5076a578c299853f17a2064c357875117ae166c1598bc88787003c38743b5876a150c1da81930786062432f92d90a76526443787630b22166c21dc75117ad0f0e1da85590aaa18845ee8bdf29321b9422e886b0ea2220c5b687ff17ce2c4c2cd8bec876b197c30e83c3153a2f24b8283b4878710ec1e18bc88877197c5f183b50ae214fc20cc00705c21e6a1e1c419050202f432f843d25b20ed405985590ae239d21dac47107ee10f496c8bd10aa21d445eb84e922f614745b583c9024a3e620f4c5f703d258221a0d7432cfa49d41b4861f04b20bac4d942a596ae33642b28c8c848b1fac0124237802210ea009c1cb002503e61009274804b438c7f591090eea36e2009c0250ea2009438386ff0eb20eacad1817f02e606041d683a525aa08dc34f86a3090e03e42c693750612100c0e8833f0af6004a05bc7ab18b1004e122852d0c4a187498182a5035602dc1448193155e14ec009424598f215dc38a80b6846f0ed42958c79016e12ec0a787eb03520e2c43f8bd1179e14dc0c4414f98a6312429b82a6816f44848c3917f227e3fe46e590f70cc61dd2012d5a302e60e948e6814f0a1656e42828499090e047c01297670d8d0096282823707ee0eb43a9871b2a9216ac31185a52a7e15fc9b580250f9a1a9405b83f50e82116a09cca5b14ca14dc09c41b58a6e0912031c06305ea087427883c2808706d4021422784a64e52106c3dd286d06a624083c50cc6089c1a08e13035208321a0c1b3035a3c92113c3c50902198c5bd8340801f0d0c00740cd9efa36d48a08eef21b244d40668227008d1cbe38894188027004c397435f80260d7a15ec0130579157e009855e8e47004c391471980261c62333c0130ccd013e009804e8fdb004c3f6481580262eca3fec01316791fa60098ade8f9f004c5cc47b580262ce23d5c01319a91e7e0098a668f27004c5a3475b8026303a298c0130a611d5e0098c828977004c25d437d80260df23aac0130f55036600980d88bc3004c2f0474d80261fa2398c013106d1cae00997d08e2b004c966470580264bca37ac01325951b1e009875a8d1b004c4a4468180262f02339c013175519be0098aea8cd7004c57c464f80262a12324c01315c118860098be88c1b004c6344601802630422f5c01316cd169e0098ad68b47004c5b14587802633c22c1c013153115ae0098bc68a97004c57e45458026315a2a0c013191d14d60098af28a4b004c564452180262bea265c013192d12fe0098c6c895b004c67a447d802629c220bc01319c90fb60098b0c879f004c5b4436580262d6a1a5c01314150bb60098c22854f004c632426b80262ada101c013189907d60098b86839b004c599418980262f620b6c01318bd05460098944828b004c51b4139802629b2090c013149903de22388a881d30ba442f40d587da5d0c292836f082e1064053c2eb005d003e38e834b0e0a32a400785470ea20ea41d583a10e021c2c384832b0af612ac0f8845d05b2029c06a8a19027203dc0fa812105da553417881cd0b5e59c4b528535247602f40bc80e90026121401e810f09965ccc508883728b621e43e192c5040639742c58e1c82731c7460d818b02021f2cb3340d58e0a1c041d083ab001e146c053c0130e3a0d2c654851f0a7e054415387228033004c52b400f86961d441d583a10e3a1c04382870b1952522c00180190a42003a00cc3ab0e161d44380871d06961c14654834907520e843ac87092a66029c06a83e900f6522c001871d112e14fcbb28151016e04e40a2825d087a0064087806a803300640cf83c101be0d9401a8227136e4ada0a2c0b726d603a40ec8d2b0b5503a60098c0b14ce5cca06ac07b0e3a0d240748a1901aa0a8423e954d015a12b2074c07b02da05bc1f881452661035603d97650171029e009871d2a660eac38587510e020d2c3828ca92916000c1a483a907421d64384826b014e0354074818901b6225c29f8151124607646158a67181a4bb20ecc01312d201ac25f8836831310f40c440e986720a8499881d910422e7423183de81ab11f406a8248814f09ac38e953307560d241d48759079e4dac31b80a7087a03a2053d571014e026a1e7c71d07561c2c3a8870106961c1465483a10e12522c00188970a7e118c1e785aa88c71c7423192ea8a7b05a43304535ab56185c2d3451787f60ff4691451399f6147c4b444f786b2525c2b5800e89eb05e41d844d5a9324d24653432180265df2146c01306422cc45a38a250326166c58f853b09aa0a3458e44d580262c7c1598b128643004c59881930b3628945a38353161a14ec1908b0b05662c12190cb31051b0a343a984d4851b2cc41468b15160d0a360098b3109ea2c7c46288c116021b243998b47064228942cd853b2c4e156c42c942f103a257c146887b1a3e4e246698b1d0c5218bc3d683fb03861d9437a864f153913d63998b3109aa2cc40588b0289ab2c8458783531691132633686712bfd0a0e29b8b5f10da20d43fb862b0a9610cc98f82830d12239225fc3910e310556009854481bb3224643405380a603742c2815483eb03dc0fa447f93ce3032211c613252906c679881b11cb6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5465883c506322bb40628b268a3b004c166840911250e3e1c78f568a2f151c4038c7883a30eac0ab8539060e07441158f7a83630e943ac8d1d036104ce09b81331dcd142e3da873082272b7457b8ac502262b4a26fc54d1695129631292aa893314fc4598d0485f7155c17d448b87364cbc35d817b2cfd028679680a119010a4e1498f8686373df4880831b2255121e29f8d0a888f5d140bb976a887f02cc591442188424b7a200cb2b0326526459743f38f5e5262187c73101621c6212bcc5504ae1f3c1878b6f27762ef2127c53307b107de1d68bf4823b50349d781f729e217c41e5824f023a167a1f7c67d27c90f66b608a4b13d90f56306843718a90f3601783cb272d0ed65749373158d0e3e1438df6868b1fc43d3864301661564919433986ee0dc4300432b994e11c2194c03b28de5c742ba405198c618ac02842fda4be1d8417e4325902a30a2185d341180a4cfa102c2050a2e0fbc8be4105965a0f647d68b2d07b206b470b403b8076041437186e50d3a0e5c9c291a127c221145bf8aaf09be314201dc03b0616041436e832509d22e12192c1050aaa1a74b8786e50e821d0c8ab836927c23e8c0ce81b320ca54bc73c430b8dca0fdcb6d803b8dca1a741cb836902d615d434e839706d21a4434d86e50dba041418582e7270a4f849e086e30426468431282590ea600ec0bb853302d6057419285d327be1c9c21e822710ca4a0cab38d4b05610c961cb869b0dca1b749e0869d234209641b486250d22041418582e7270a4f8437182130ea600ec186c16b02a900ee9e08163005e05ac01d830d075622a468a840106520cac61485490a6e0c92195c4e50a7615ca194d3c92d26111a01dc16b2782122429b853b185200ec0b993a3094900ee1d789c100750c96544915a86171d04185430d855231ec978834486171d4c08286dd0dca1a743a1938527c215540928f89071a14842a583f709d23e8a173c39727410b96113933306dd062603c82c32da1048e85986b921690416372847081c71a94aa4936b0b55030601f8b6a811f02ac9bb403f876a2f6c36a81891792023c5e98bd10aae4a6c43c88770ffe1d8401f8193061653745ea862f14361d645eb91bb0662038c588403f876a2f6c5e48bd10aae023c5e98189253621e43ff864b0daa0304002811f0d1e2f5450d862f23662f3c22b94e70a7e138c18682e517ae09dc01f847103de0f5428684b70cc2048c173810485cb539c271853f023e1aa437c832b120e4f0c17b82e50a7903061da8bdb17922f442ab808f17a6062494d88770ec221e43ff87c30daa2c4435891a5143618dc19491d503e607b406085330b7e2f54167875917ae2e04b948a9d0b961954b5488692886188cac4833881830ed45ed8bc917a2155c0478bd303124a6c43b87611622469450d832903da07cc0ef863710f21cbc22486c110f620d41928bd7071e16941e5875917aa18ac44591b3055a2f3c28695ad0cc2030408a80ab09150e3e0c485cb0bde27645ea4329876a2f6c5e48bd10aae023c5e98189253621dc3b091a5143621e43ff887b106a0ca42e589d92e522f5401f8bd6864b062435487ff0f7a2c44956872f06622fb4224928705fd038eab4940d12fa2a72047cbc9064a06241c78b110d620f345ea92ad011e0ed45ed864b0daa1c441f984710ad24954a8d887910ee18a42fe862f1096286c22585dd03261b0407181532392213c5eb43f383121ac41da8bdb0c961b545e8855708e61cd42ff862f10f6286c3fb85dd0d7e2d5443443cd876a2f6c0c48317235d0e3e1da8bdb17921b540c483cd17aa00141c743cd811e0ed45ed86d507e50c9604783b517b61b541928bd5079a0fce3188189179255a450d862f058e19641da8bdb0eb22f5c3548bd111fa46cc43c8877179e1ffc3b094dd0e4e064c29994e7023e138c60e84870cf2556caa38190879b0c945ea808f0cb20ed45ed8bc90c96062458886b106ee0b1c50d86332c3602ac3ac8bd706622f442ab88fd1a1e21e42e587ff0cf22fb421f84e90bce11c2192c08f076a2f6c5e481890c560f340028b11255a2f442ab9277236621ec5e7883513da172c19286df0d6e2e741e1846309f2569a192c1890d620ed45ed8bd706621b54663839110f2237c3e185cb258a0c940fd81252d4a11c21e6c3b517b606245e486d5071f064c5e8830b8d5e155c29d85be811f0ed45ed8bc90c961b540c48a9d071e12645ea952710f621dc41a8761079a2f5c047830b032652645e8430b8dbe0ed45ed818917aa18ac5e486b7000a2c441bb8a1b17a24b642ab830b2366222c2e58bcf055a216c23183c309f214041ef833f195a53cc91d408f876a2f6c0c4862b26de023c35783f2879b0ed45ed8a9d071e062424c8bd50d522164285800509322f541da8bdb153a0e3c0c4952710f21ffc35488591076142c29987bd16224ab4477837706622fb42e58a1b09c6038c19486c1079a077c17f8107295a4f1468092648a1706240c9853b17a112661da8bdb153a0e3c5e4864b0daa06243288bd1249221e443b87ff0ec2116c0c986af0a76508450d85dd18fa50345eb925d1621121e0c485cb0bca2e3c5eb445b8bba194431886c12ece446ca7996952c2d10ee3289695105617148e48a1c876b2f441da847103122f2421d8193111e5b7a21dcbc90ea22f5c1da847109d2) (ReplayFast.packedGroup 6 0x1d4c0658351023602641d183ad06a20ea49f0815a8133026429f808918f215dc33b82c707460eb416780cc81b71e7c1ac8d35060901ae035879f225503360ec879f0bc5032e03f82d50be5029617a82d7020608a43034099875a1d4c0014089859e0b4c16a83ad075219c433a866d120e047c9e183070d42075409a918d0992061a029c1f5097e1e94238404b80a6012a03ac6fd00c73b7c17a819e80b7146c0b586b90ee1016617a975e806b0bd401a806309de13ac39b4035806a06f43cb4057869628344fb837914021b543ef94912b49015635484f10a6e153c3938d4310de0fec98c405386722cc2025c5e1166100de119812e80573d341438dea8053098c2c04023a66613da00dcf7d2256067481e400180aa2ed402a829d050218d4a4b81d700020164668801b21c636e4078912a8037075c02a829d00ae006c9da805a8037075c0798055053a0a6c14080570096138c31a9497000200ac014802301f603f407f80b92b520dbc03c80db041e05643f386e71816014c2c7806d0022363c01b88510036209202bc04b09c6015431a949703ae015c02c934102964cfca8680f3176a00ac014802301fa0a6c14e9541017256a41b787e70dce036c95a81592b7601d460580530b1e1ea46c78fbd011225a203acd4121c636e47f5904700d6133403a834d2115012e04c80550c6a525c0eb800100b2012c5da8281014a33048798dc701965f2484840cb83ae012c02c800100aa525c31a8099176a0a040528cc121e6371ca9f825d0f6102968748dc10f620974130953f2119026602a8635292e075c02586c3176a0a0404c8d4514be45c204cc1d70002016466090f31b8e03c489d405b852e0eba02ac05503ae02f405d80232a15015602580492172015402d95a9004e02641d6909705464a34a6a85b92966431485e86631279016e024901300aa42d402d8049292e367c140800100b24c9c84b87b104c642b202dc1971f8d01560248299212e525c6cf81d700aa3f1c992807725c10156140805925b6098c02490ac806f015402b805b1b1e40947da80372009027659f861116b9025621982ec80cb0eb41dd84c2804b2cec5418a0716b218442f54013886e1832004c06500120fac56c40098396055c0328083042a141c2348ad90dd602741d28013075a0eac3ac800902ee060c29f857518f21c1c37d8101004a2e0c1c88aa2804b009489540098396055c0328083019a0e941d68009054208ac29c850715b21adc00982070bb607449ce954f013a02940658c790eb2085423486eb0756138c2eb81011706316c18d809506d605d4069409583821fb43cf87310362142c26f875b0c8a2f941688a428013033404e801300ca2b640ab85070396020c05280cb18f20eb43ac821508d21bac1d580950a7208ac08093cd013a004c0328ad902ae141c0e58083019631e410a84690dd60e941d683ab021205d45cd800904ea04e2084c10909c209fc10e90868213442472581ad1fb504063868953043a1da2069cb9b001209d42984095819a0274009806515b2055c28381cb010602940658c79075a1bac1d283ab05124f3404a8757001102560328ad907560e9404e80a50026055c28381cb0106032c63c80cd0d6e4f3437f8707075a0a240698109078e47242e387590cba08fc04a826d015a009c08041098d4a11641ef85c702031d5c20740d3846e3502066c0130a21032e2d893210c2e07a2052c09d0af5019604e83a500260eb41d583e90822102420181010a0a1bac066817502ee5f54381857b08fe064c004871502d258f417b806501961df405290cf1eca3b6409b8a08819735d46e08dbf0f6e360a052c1d70196098c90180a502661ddc7488fab1ee64e447ca40099b96456c87b91211f4e3c24004913e819b0eb42068403081210441f4809d074a004c1d580cd02120a049e69497052a11fc2bd8b1b035212041e284e10e4a034c5d382bb1fb504260668183020214141d583a5081a1d64201840908220274009957102124f341d682950dd60fa40408901035212041e280d3029a1db41088b8306321e841c88aed135e087423c8fe2829b5ba430e95ef0e29042606695710306040428283ab074a0eb4206875908061044040809d02125ba430d814d15461202084c1c1273a08440848489035232ec256853b19dd033604e857b019904265c18bbd174a2eb413e856a819b0eac1d281010a0a0eb4009809d08221034204875902e21c740a6870303d6019423f87c907d21bec066824515460e2c96c40cd83ae36d48968fe11dde43640668f7d01961814084888082e305540c74101813a140436381cb02ae17ca07cc0f9062e2e2207cc3830181027607c8753013903e63a88ad8813b0b341fb871b074a004c1d683ab0102104420484030a024d6c07c817502ee0f1c9e186c1078e2754bea8aa10202027410091a0813b2e0c07381712696083c19d809d12ae0c643d0848904ea0fd410b875b0f3d03e61fb82cd26b6100c204841107d20204234871b074a004c1d683ab01f21a5434d848308ae1d7c9bd818f0a5a196c29040f987560e94166840907ee1404631935b0806104428e85330a7e124407c85a52c1a5524314939d056e2e0c8ea87a1054e1aa4393826f10d60dd44028c0717ee16ec5fe40f9807600e407c452d93aa15d43a5452197061db4ab8821107ea)) (q (ReplayFast.packedGroup 6 0x314c01c8b83054e0e444ee80c1003a2cbc8c8803f0ba6218200ec2a70072159c5c1945b13ba21dc060805b0d721b541c8949102ba0dac55982fd29a6007422a82db06ee28cc48e933d23361a7449883a30b6e541462d80a91cc9016e5c182a70072159ca2d88770daa0e44a48815d13ba0304360836b05fa14dc43e8763003a0e7c12a8b2f03820eb41bb85931466138ca82817f278900765c186d50072159c28782a728b6007443b925f234e314c0a793f511b6030435885d323222cba01fc68f013d00e60528039180e02646658b8300ca318c153838300b604943549791082629943478b608073016c03282a7014a00e463186a901322e0c238803f09d25e445f580c7146500e615393df013211c4032805b18c62e0c0928039007e0e0c20980c78d1e2cba01cc0c718ce016c3608c4908ae1c7401d803901d21a92063c0c700ca318c153809908e213a49ef8b83174232bc8558b2e81eb00ec08b405b80ca0a9c0258c2b013213142828c9f18c62e0c092855500b62e545f7838308260e245a2405b8096016c614406580ca029602d8c4880cb1d44032803f170501966338b831a3a0b7c62480cd0132121c0ae847f256621dc8d3835d0c12576c6248b830daa026405280651565026604c8c4881b70e6421e8d4b224d026602580990a51032e370845d275e503466795b30e0e5f4a04cc45d01321b8435b84f9078614fc41e834701e6333204cc6c70dca15c49d980cb019a036c1d1853f2f1e059425e95e30b6210f4999857d0c2e18941d2809905c2244204cc2a709f6561c0f280990df903c62488a5e81b714fcbb540cd809614a2065c571072e225a063c357054d02961538b2f04e22f52035c7110ec20fbc425404b809601ac1538c5308d2139c5c1962710ee1d842008c53054e2e0c035855b0d5e14ec1c587dd06a6318c04f8a472ad2503462d8ab30b96091a04fd3df054d01ae5c1806b013e012e0258c66813f0a9c62986d51a7e3122035c05b0181012e03583130182166c3758469069e012c5c1809f0a0a029435c851b0ae9029601d8397054e1abc234871127661f9ca379157071a044c16d8a82813f00ec1a7804b170602949d9839703c2016c04f8ae6814b0e5c01d81e10ae2312404fc2a718a620bc59740998b120dcc1ba8a0681271adc27c84550dc24d8c9ac86ef030a2f0a044c8d9057e525c124406b8ea2318a034c0bd176a009c2e14065a7e2115c29f811f1a0a46c40b4855d0af6088a025c9b505490106020806b1caa06848954041a06a386c0dc903c804711ac11a8eff0b0a3ab200bc03b2671004607a80072cbd002e1d180110cee1d640058a2500461ccc16782c705aa0eb49fb80171c8a0fe41dd85791151005e00882c705aa0e8c9fb800b059e0eb40aa830d02de5a440208186802319dc3ac800b144a008c39982cf058e0b541d183ad002e0e9c02f801106fa1c8c1dd810f0919004616380230e66043c00b86770eb2002c5128011099219c433683a9059e0b1c1d183ad00d205540bd85230c4e3004b7d84390519005e1d183ad09ee19dc3ac800b144a0b3c16a83ad00ca055438a86531c8a005c0c683bb0ce2012a032c00b059e0b1c16a83a3075a1c7433686712bee4634391804181e60172011c00b0eb20e8c01185470ea6010444b8a250ab22d0a020c0230a8e002c16782c70eb20b541d68a2502aa391433b88a901760eea011c00b058e1d641d183ad0ea628943d5804102aa4aa4011897e809717e48c640418ce20b3c33682d50e3a46341d182c7075a012c0208186809719c416a82c70e3a02ec336800b07461d4c3ac8a250f560eb40258627192a148c4bf404b82d205ac33882cf0cea19dc1d48759001628943a982c7075a076c12d96fb0e6200b42898ee50b51010607981f6802f0b3c1d6877b0081002e065800b01120eb41a88017028e19d40c381e30bb1005e1a882d305aa005c199800b07460b1c1d68527030d005e00b83ad1081002e16382d5268a0ea400583a3002e1d4c2638089059e0b1c1d69531009605ac29f80650a262a7c2464065874619d41d695310ea60b3c163875918aa1e7c0f3806b00ca13441c9973280d70694b72406580d6068472a404b874619d433683ad181254c400580170ea6131c04482cf058e012c2bc8979018e024c9e0816302ce583c0178e652ab20f5c24b835102360e4c03240938f3e036c37e404b8ea615e41d186750cda0eb460495310016022416782d30022027c31381d30bb1002e3a9867700160b5408d85f306a1002e00585790a3e0b3c16a83ad1399002e00b84c708aa022416782c705a60e8c1d684d909ae03ec34886990dce127c108800b0cda19d4264820501e64f1429f8085278a11a4025817d1a225a34279897900ca0e4c235806d12d20bd410d82d680cb02148ab912b2212411c38b80351de9012e9ac817b25ed0106232818c802f0e8c1698759011202643a98469059e0b1c16a83ad047a4f34a98867500964f04456851727ee583c55d85770776042c063809300820ac400b83c10dfa0fec052404b8eb20b4c11e83a30ea60b3c163804b18aa1e7c12b838116120cc487d404b858e0b5405d93cd075a1d64169823d0776024c1d186752a621d4c16782c7021e0174158801700ca173cb99815d05ea0fec114804b0e620c3c38c8b17118a46ac0e282d68133) (q (ReplayFast.packedGroup 6 0x36e35b848709f24e2a01dc65f0075004632f8010803b197c06d400b801600720b8c45b003905be21d801c80a3197c028415b8cbe1002047c08f0039047608e801c82b321a400e40198cbe006206ec65f01b903de32f80f6817f02fc00e407180e200720abc65f0ba5054e69e801c829f197c333414d99c200720a3c785003904e632f8bfa826b0d5400e41338ba20072097d3770039049e32f8d2a8247197c9af411bac62007208cc65f0fe9045e318801c8227290400e410fad2a0072085c6bf00390426b16801c820b177400e41038eb2007207ac6550039037e328801c817318cc00e40a78cbe197204fc2c1003902663a9801c80cf1aa43588b30809f1adc210404b8c9e2a1c53c948914f900fe3a98010807b15e4527403b8022013a00bc2eb05d239943424011803a00ec00883970ea200f400b803f0e961f9c309861f0c3a18b444b91a10d2e1a8c01b93fb0eae0ef469d83cb02aa0fdc0338a24807f00f400e8751072e00440258099013e15c401f409f872e18b401e80bd0022007404f857481330e5c01d8102802f00f41cb80110076007400b80a70aea078404c40a7803a004401e8017072e18b405e8571013f05ac686843d27c2120204cc01d002200f400b804b0ea20e5c2ba803f814e00fc135862b0d52026453b8ac3157e173429b87270ec224bc54640998d52026498e8ae481331d5c535404b8ea20e5c29a8ac1144a3154549862b0d52190407a88ad14fe15d4198803f15de1734b64885d106a34343324017872e1d4401d804b0e96225c3f3801702ba1d5c04c809f0a6a2b0462a8ae30d522e7a04fc7e7014e027c292866b0c9e19bc15e85cd0d5a524c8af85b51021027e3548b5f10d621943ff9283013e29aca498ae4814f2cc41da854a813f29dc1df955681332a4c2c18a8d06022a5a01ec3972cfa00f4af295ec807b0e5c31693f10ea200f4b8783970c5a00dcb3e836704160264162809f2b2203cc0568e450e460f2c245409fae1e196c129839705560264093862d006e59f40b58367003a15d404f80a7000e055424240a7803a001c38a403d928e02e201bc2e9014d00ae0ba8248802300ac1d48751072e0a0401d801d00221b0cb6a9475000a4eac0f09211120e119c97183b70c3248aa008c03701be004401583970c5a0c3401e403781be004401583970c5a4f0414083ad0ea2064401b8e4505ce0b24139869704624ea4b2640df872e18b40088397005600f40b18397278200bc360839700224f0419a801d000e0f2c253403d875a466c552401180560e5c1d6828101e6004406f8745020a05ec01e4105872e00ac1d6810523365abc93a41058022037c00e8007115a03cc1cb8281021200ec2ba86c105e1037e08a801d000e00ac1cb93c1075a00ec3a584f70c3e059c0bd83cd2341004601583ad0ea20e5c00e8a2501be13dc0bd801104f25aca06fc02b01e60e5c14083ad0e8a00f402f816b02f61c54242403d8e3e49d402e86192bed00ae00e80df020a0e5c9e0803d055e0a040e593f700561f9c44b8017042605dc085402b872e037c14081cb27ee1a0c9e0801d007a0abc087802b04ce4d540408445035100ae00e803d055e037c08783970502072c9fb8683020a28441d5827b071a32c40d3802a821f0e5c14081cb27ee04149e0816b02ee0424109810b8a6208b2084c16b007e15d2082c39705020b9c8cd81732a5e05d413a8c7302ee4a741168715000e4a2206fc39701be041401d874b0c3e0c2c1d7410581be1c7c1d784d30d2e4d041b440df820a017401e803b0ea2059c0b5816327820ebc06f8745050200742ba81e1136617a4b498213267611141588663039e173c0ce81a1050a378a06fc04b0fce1d4400e83af0bd25a4c99d844501bd04163a8828100764fdc4a3810383c20ca2080c70314bd00f61cb803c81af06540cc8e40807b035c080803d020a4d041d7410181ae0a04080933308d9040617280bb0d2e01dc23040d78502040406b93f6820300ec00e81030202001c34183c502ce058c0bb817327824a242518335005e46841d9861f2fc21d2a081c16b088e4f841e2410182021a0c1e24101829205dc38a8e3f1ec606cc87040ff8866156421340fb89da09a2074c02d0231033629b87da818f08e411740a587161e8a021c1b70085027e22f820c81330e6c203407180fe17ca025c03b28dd00e600085f4804b1014a57401d803a319c01c80a500e21d446318099072e027c01c804b054e51cc4329283004a031c1b5815d292631c2012c09f054e01c43a88c6328e621ac04c83970072143c07a80cd02ba466c1b5836924ea2e0c01286970c32054a066c039013e0a9c3a88c6328e621949419493183d01c606080390a1e053c01c815f013e0a9c03888652506470ca4988191919027e0258529054e027c1b98b2f0d1e027c15383751465027e04f8039014b143c0a7409f8132029404f80c0818f2e0c9e0804b15a60e340638cb30fce588401f86b9109213148aa409f8072143c04f890d072e027c01c850f2ec2033204fc0e9054e1d4463186a900720dac0ae8089013e1c9c432928327a903a61cb803f019b2acc9e080c718b500fe9e0962106820f7401f40c797060e342d781ff0426048a052c01d18cd026601c850f054901962b3880f2c09007600e80cc80b74f041d98311068200fe0b18738803b) (ReplayFast.packedGroup 6 0x960558544800f020c01682ed02be00142b2841500a2012c01c8011000e0e64012865b08aa1b9438d86c125d625d40348c4706220f8404080e280d32864a6b831d00d1009632d84550dca004438d86c1004a25d46238a19063a03f4034cd512529012e176804b00d100561b8801480d3190420a80690fe603fc2a2406982be497c8d394930f1e1d5a025c0b304d500e637280112766012c39f9333086a00e4ac38cfe80731b949d983d1296600e473a84330a89012e22a86e5000e135c1e880391c2202ec05e807b177d00e6059804b0cd610cc2e686cb0b6500b6041800500a200441fb8575007201a41f394af07ca00b431140698dc6195c3f393b307420e94096806907623b7c4c3873f0de656d41e040398aea004401c86e30cae1f9c2e0943127660e949aa8bb5025a039c1d8403985da057c2ba856500a21c6c01c80c5016a0e1c12180b31fd618a47088747013503162b2815f07323fac1c186730ff21a0201cc2ed0aea0fdc0088083000a15940628399276649e401c817302ee52b201cc0e7007211a40219327292e4c949a596070f8a01e408c969301d60454102820f12a62254a018768818b014417685750aca020c008871b016a4ccc1c38243016618a473087470e86125205ac6490ff219aa057c56102be113c36682df01a204941c182410f82200c25a40ab886619043fb8835084a4de44f640838106014451280ab016a289402891bd0e2a10cc32084150a9e057ca498813102e4a0c3fb92af10364f3c07f85950b4e02bc0d088d902425c9c3458ca2816b289417680ab8a9e057c29b8bbb10ca4a0c1ed40a9977621b441686ed06a611045c8408380220c940288c2906a62e340288c290d56166c512853b0565014662a860d002201445ff8be70c5633b498e815717e10146306871b00a2153c29b808302be06741b98b31000a02a432d874e80a3321400980510c1a18ac1b98375166229740028c29293221b441a89ef13d901462ac84330c821834315872d00a22b3c61d886d10ca070c0e28835238627b41fe80ab14ba4fb45d840ab934e268c12e830314762ec2054c62b02be12cc9148ad48107057c3158537245206741ba8373103d010e0218082814f0c8400540a380ce1c9a000c0450002384204bc69714bd01fe4ff868714a9010e0d280431bd6068c797404d835204d2015c1ab0099005e018801700fe025c385802b075e0e54ab89504812f005c03f8097005700aca974097802e025c04fc3952665025e0398011002e01fc04b8031049a4e849e083af0d3a003c185803d2a0a05f4001407f857e017a00bc017074600c403f95eb02f2541203fc0730022005c1d1816b06c20e841d280310e3e54140be817900fe04040a7817f014501fe0398011002e0e8c1d283612a0a02ac0bc817d02d62474018871f00061b846a78715013e260c094807f019203dc61589791315027e00b816b2b99005e00b83ad1019005e00b807300224e8434e93c10062059c0b5808f007a1c2c27e84ff0475023e63c85770105005e03980112742082c018871f02021c8493c93c1241e18b41758011005e005c1dc80a72481020e0a082ca80e7040c018406f829230149da406b8212027c252930702b100c6855803f0061012e29a80b30a8100c603781b9010601ac12e8a250ab6012c94e851b05160dfc29981530c76037c39d8a2310f621e43d687ff011e02d4018860d00ce257c1488c5d03fe2e12018ca23144a156c39d88790ffe02d404787c300620734024c1f5170205b2018c793144a156c39d88790fde21ec3d6895f051e0a440c98049043201cca6f80310152070c21740b5956a02d453a408f90f21ffc512855b008a023c05480b3156a02d60c9925d151502a661088790ffe1fbc5128c1500e6537c2cd91bb00421d943fe408f887e29d2025c06b00de28942ad81b90236020ca79824d011e02ec097800b123a09740aa87150af2133c406813d218643dc73e81071e121e6414380c52242012c05a406f837222b403785790e3e09340478083017604bc054800b101a04f4087814d02fa1a5c34e80370d760ec41d986852a85043e61c8002820f4cfc0a083a1059501be456897900dd02e61d081b280df22b412681b9011e020c05d812f001624749178579101a05041d886fd027a0b2c0be869300de018c3a689828147260c03a874c80d701ac25f40838172020a038c5330a3612ea035c1b9166a31ac0de84bb03722cd463581bd189e019c05c8c5902362e242a786cf05b60cc4417819300d61f0440188570b765ca423885cb00e2020e07a83952d7901c65c48ab929e60e3408797c5064501ae59a8b8905b6093409780a90236077c0058c4f011e24743dd806b05fe113c08384710faa07b40f980710146020c0a6857902e213ec3d941bd8e3e4d9c94e851b05160b641bf853f0212054c5c481931572037c367833118c246ec0ff87be8373004419041b7826e20248184141916e33e209ec0f309e904de0a08137027a3cec0798eb08367392c17a8dda83630a4c30a8e7d03663e9a0d6c4db0c723df40d98e54834b010c0d281b91bc1069e2c3854f082d06762a787c7113906660b380368277115ca73978f2b5a121c2608882822702fc00593f102261ba409d844303de0772082c1052819065e0028102831f18bc3ee417fa41a15da0bdc4570931)))) (q (q (ReplayFast.packedGroup 6 0x21c41bf876f0a56019c0ae93648033026400892d308d200cc015845d097a15c43b7852b0d66057400c843305da18ac9b2402b88d200aa019c37f2ed600ae2a1809900224b4c1fb84330272064c17684e50896526429d86af1a9a21ac36b802c80331dbc16e8c2b0a8a00643598a3c8053156cb9540018036005c1ca80292ae20004758819f0066376a000c017074200a401b83952ae2006c1d180010b7a409406b87891fa605f4ac390f7049611d48794001802e0e840148037072a55c400d800d007e1c7c1a7803b026e089401594d30ee2062c1d88533000208247148fbd008a2464077808b00b226bc3bf87870ff61e343e887e504ca058419e837b0d9e346c02a8b64800314cc11280cf007a0004032803504be12847e0810101e24f6c0fc403d819e089448c80ef00b21e1c3c087fb0fa21f943ca8265067a0dec0e386cf1a36239c5ae8055135d00ae00b801b074200a41ca9571006e00ec09b800d007e0d3c0ae816b02fa00ac4c1803d019e015c12f80e129e601040cd84931c6901061c78f5714fa157c3278a73062a0c7c47c8537156100f679d8e29092603b437887fb2a7e0432015c02b005100ee0d790312c3e05f4ac380cf224244742c58474806f005c1ca95710036018c05c803705ea00ac0d740378036005c1ca957100c63ac4019c1951d3600ae9708077074d00a600b83a100360e8c1ca81870052228c01580b9148a00cc76c8ee7010e0bcc76394f31d7100ce17a82f9219e41fc04394f3214500ae00b83a10036061c0149587010a0e544519279032214cc0b5836102ba003401f8065005629f42af8a7f269a193a015c18702d60574006803f069e00ac2d183cf06f60d943f087e313fa1e0c3bc8111104d00ae0c88533030e05ac0ae803f0c5e0274006871f0c9a513468d928510ee2cc43b081031a9e2d02014c01b030e05ac0ae801707461f141d0800d007e0d3c0db802900560cdc2de807504c6015a014ceb1204a40c46c78f3b05ea00a2015c01b030e027c00b401b874a005e0158037004e00ac006803f003600cc316816b27820ebc00b870126821c24385805b007a15d428b90472256438c8458f8922ae457c067821f07fa039477a82f9008d00ce01d81028037009c015803f00164f0401993f124224e4c02f82590036226cb8e808e806700cc9e0802b001a00fc00b960f02d615e44bc80430082411c730908b25c24d040799587008a030c09891091dea455c1108034804f00fc053802b007e012c02683af2682009c9f89332809b00ac854804b005600fc1d79341004d012e0158037801a00fc0a483ab02d605dc0b988b92bca15e40d6847b107e06c417a874c80674c9c015c03f06d618b402e94170d0600ac01980d50af100ce31692750c320da434b803727fe5d0c8cd80330766591a019c05d0d060dac3169417005607240e583ad24ea18941b482eb0d461a7401b803f077a00cc02685790af6102c29f804b15b500ce93a862506d618b402e94170d0600ac1b486a3006e0ef4ba1869d0c06491414a818303020eb41e2800d17c207240e5803f024e040c24783ab23c61d9c26e8aed027e2e5c25885770de600cc29f8c55108e2b3202ed2750c3e18641b482eb06d6466c38f806f030e55c402e812900ee4632037d27501e6089c02e40659402280c1a58a0d00ca279202dc9252c1e0eba013c7210085006e9a092e102460eba006c03f001a145455c838d1711003694f807d003600341b5837f075a4c9c021401b801a0b0c15f93f1270a4dac17586a30d3a1a5c1bf93c106d60ea40058253007e1c7c00d809706421c3c01386852b7a059c35e84230b59009e1b5825300364f049c284d1033203cc9c286a3004e185c2ce83bc804f009c15f9691270a1a5c1d693f12e361c8a00dd2791491003602d938505b20dfc9e0836b00364fc4129803f02d60034081806f075e005c18589250e1633ac28b80030a6605f45cd8a11072201fc9728a6114d21ac436d877280df4f041b5825300f220349f881cb07e254fc1b5817502ee05cc129806f0dd605ac01f834912f2034a006c37f06d6094c01f800d01060c8407a818881074f041b5825300f357944ab400da7820dac9f882530019016e01f929f0af100361d7800d0105006e94f80bb06fe00fc1b5801b00b649e4047401b80f200fc05d837f253e0dac00b80ab016a016c93c85770122031c9f8938500364dac1d488a080b74a7c03e805a81230dfc05d836b264e0eba03cc37f06d6005c03c408381060eba03cc09104a602b4b48877b00f24f044ab407d807e15e202dd385253e0dac01f80b527e2016c14f80ab00fa4c94993807926d62e6a03ed38506fe02ec1b58163007e4fc406282530266010c06480f302520c2c03e84b926d6018202dc37f278202ec94f836b02c6059c9c2893100b61a5c20f803f016a05f40bc949709521c544bf40c98eaa0e442c38433099502ee94f80ba818b0f3c1c883ec81770dfc1d693f1007e0dac0e5817507e20924a9f80ab016a15e45cd40b58e0a069a055ca11072211f204dc00f075d020e0638956810309441ce407b80ce1ca2034c5df02d9012e2fb843080730014512402d82562dfa012c62b0866219a00ac15f000a1bd432b84550dca00442b28641082a1c6c36092eb12ea286420d93e701b2009440994930a321d3429886890029) (q (ReplayFast.packedGroup 6 0x22b43b881930a8e1abc4af802910f621e443b87ad0fee20143b094210e4e27ac5088a2f0bf617fc016cca708e247bc5138291085607fc1e8810b146100a6009801928a2516c54540018012000c01185330002040c5d48865232600cc009800d003251444058ab48003008c0c280130e6600b40148579000100b60048003002614cc00683770c5e2c0c595855b0fba040c03340238026006c00c80090a3606340c582550ef603cc05085310e2a0ddc1cf874c8007004c006802d0326004c45687330af2008c23886d3001200ccabc88770ec200b40c98005006e000c5af87730cfe2ca4b5b8b228007001400480130e6614cc3a691a50a62006c00b8003049a18dc31e83a325821daa01bc0090c5618fc01c801280470024019957910ee1d8401681930d820014315863f002600dc01180398062028c1ea8531116a1d32011d57910f620d4315871f0dd6353c96f888509f20bac17480f319524ed4305814b009e56f49b184b90b961684299806d00460f8c5f9821d180500de002800900262cac3b991a50a6628bc01884f9009d00ce2b396cc805b002431f8013005a151c2ad8cbf0ada15bc2388c1902d611dc61b97b2805b004c00486af2af221dc3b08b5f0a66345c28d83f31889008601c8b2a8027004c060800900424a940168b2901622cc4591864b274e27ec1c28b2b2e3221dc3b080330a7e21ec41a8733006e18ac44589d9055a172c00780db02ba05940b495db14ea09240bc8508806f004c060800900424a940588103166100ce004815b020500b600980c100120084952802d0ac62c8a016c02101824acc43e876310ee497c43d88350fee0024009850f254a02c459888c711962cac3a68b230286040a010c0130182002458184e716fd004e004801316fe1b0c01081030686065c315819329ba14ec452886d10de11c441a876307b22dda010c00900262dfc0608b850d921aa40108a5106ea18bc2398b768043004c5c28b7f005a21548c98020805b004c5c286c916fe50342e592c70d1e064a010c8fd16ed004e06080b100121ccc0108197000a002c009879d06ea047451a4013832e315408f86c30a66004ca73845704ee0aa4254925b02760f2c074850c804303041c282df0daa002438981930d5e008429d8a25020618fc925867b10f228bc0169401148e3142016c0c10012064c010853b144a1c541c281030c7e19ec517844b004f032c238402180121abc06080b1070a1b54193885902065ecc51a8021083a48fcab48105281a2ad4a118c5c8043155c61040098a8a07d401686d50e66002430687e900620064135864d24da21ec43c88350ffe00840058033039a02fc01383a10d8a064c07d92c70406172c0b58035826a503a019c1f524da21e43ff87c30daa1ab4024972917f20cc406f85cb08e22004bdb402181b2051401b826a801307d401686d502060084019924b0406073443c873d05b61f0c0c986b7001200d400c801704d600ec01e86df0dc205b44a08470807b0e84387403b84d607d436a924b10f620b42e592a100d100d60fa802d039a080c39e81930daa492c43b82db01821adc101854d03ea00b4399872b13d2029412084710a6611249e280f30af259ea016c00d070a0302010c103006a1b84016802102d900b635a803508ba1b8401981cd0e3a07d400484ab0786172c9cf826b253e03041c2885324460f44a6b81f10f96573c01680f300c100d601981cd0e6611c401d816d006a064c35b800902f500ee36f80218d6a177c1e180098066138c01085030a0213e4004854508e2465c43e879110ee469c43c87c30aa61ccc0e6868d02a218fc0fa82db007605b401e8203115a03041c2848700a6518409293dd02ba1144229832d065e12dc0dd81bf03fa218c1e981c5011a1d7201ec5c905d900ee238803b040600f43e9403b8dbe07d42a284710aa6073439988ad0182118c1c294f7028a0ffc243809b024a14341ce85ed096d008627185450066064c01d816d004211c42a986d3232e21e4402922d007b0f44a134021839a064c35985450c7e008438a8203089a15346d981f4804315141768557005a1b7c38e87b913e213f427f84e30e6618fc0fa86d52bce00840e085330a36305c0c5846314320d6ca4b850d0102026a01dc033039a064c01a84710dc215140e681930d661b440fa82db0f16080c38e87b909c6297c2ad9627283e21f43b1803b0326138c2a282ed2b9e00b4b60853308de305ca4b82b4807707040168596806b1b442cc85450e26465c22588771a5e07d2019c1f50066172c31f803504d649b443d8835281a051406c8037855e00b433440358a8a00140c993f101820b7c1c2978710f621e443b887d106a20148d38763006a051406c8ca3065605749f8854506861b0c370872b08ba220c176824f0a5d00d64f78033806615140fa80d9028a00d413593f101820e1417d82ec806b1b543234033aad2291c0fa826b273e05b2016c0950a8900661ca8016802302640168033003202643a884af00224b4c1a9853f032500ce04c8543006600143b7403381320044969854506e618ac3a882ef00f621ac3e197591a1a31542a1853f07325dac238802b86da2dfa00cc0990032064c002876f013200ac3a8843305da0044969862b095e03745f5802c8057026421982ed0c5600640c9845700224b4cbb584bd0ae2) (ReplayFast.packedGroup 5 0x313c38e80c101f22e2416f86cf2f2228e43478b3511a20cc43e0885706461bdc5f681fb0b96138c0b7806b18c207fc55c4019800231ac3548013189e030407c8b89169a5e4429f8a3900321a3c59a401986e60cc489483a121fd004e0008c590182040c0008c6b019a0dcc59a81b514721a3c5a6400d80060304009815f001a026400c81b50a6e12cc004819d03260dcc00289fb011229d200cc62b02be1d4402880210d52341c9b24013801a030404c8b7d00262ca4002819306a61d440284013988a2df41c183730db20074556400d81820264008800d032614fcae7801700260fdc238800507921d4400c874900362e1458184e906e644c200dc383024a3e0a00cc55522f63e7427481251709005e29f80990ae21062009c0c1013200340c9800516560dcc238875118aa22c443587c30055003623485430d5e004404c853b293221bc3b18bb908e21b9422e87510ae24eccbb2800d0ab24654ae780bd0b3639d40598ab4801b004404c949910de1d8c5dc84710dca15c49d9853b08d218ac060800d16465d64553400d88ba15c4bb286e5276602643a886c30baa220c7cd8d3b07660ae40548c20801700940ca80fe801318aca4640038032000c000803f18b1000e0058001001200fc0068017189e2e241d1816b115a1dc40c985470006190ca4c886d10ca1eb43fb8835184a2b44a3280b313b20d142148a390b9607ec0ff83d100620cfc630400382d61dc42a388ad0326000401f8071171201cc51c8cfd020631ac36784ed0006350c435886f0b961ffc3b18bed0b222cd421680348013002c0048001007e28e401f800121562cd43588031184a0a0c081400b800200fc55c4009807e00042a785370c223092001c62f000253748d2942103262cd4354819718d50006001801300e6000c081800b0026003400c800900022abc5178b2b18aa193445a40018016004c000816b02ba0064004855b0052354c0048aad145a58ac594400b8026005c000836302d6057400680030012040c92c81930e2a2894357855b13fa2df469b87dc8003000c0058013002e1c7c39994d3004600043618103017e0b8ca07862504b204d41d089090612241c1af85a1005e1dc4221811323ca0ef2000c0090026008c299800d003200045578a7513d62a2c2ad86b1031d0006004800116fe284400f8b0280031934009801b0002061c0048003004614cca69800d003249b443d887910ee1eb43fb88050ec200cc2ad803713f6045c358872712be17fc01c802d032500e624d849d2c8d00de2998003001218bca1094db0d4e064c24d8146806728bc8d28b2a800300240018013004614cc00680190002))) (q (ReplayFast.packedGroup 3 0xc25f803f018207d43a8860d06a6064c00b82030e56001413582ed002a001a002c00306a6064c00281cd07060b7c00084bf288e4aec3eb87d902d9000e001800d00260c8406080130002002451c800b166a00140c980b70d5e4d745c4400b80021ac4bc88b888013030400980090c56000462c8019057e03e45c49569166a0dcc358936511a221cc0ae87f3001e1824307800b016e56b424380db0c2e52a42d08092801700040058c248013000462c8c4f0976057c004819d03260dcc0028b348033000462c801301822ae41c3976f166a00140c984b3189e2e2426a80268027040c0008019016e14cc63586a90026) (q (ReplayFast.packedGroup 1 0x11c409280090406001c0008003097e00441fb847103ea15142748353032614fc1e495cf1f3100260008003097e00fc06080af000f1d4430640058002) (ReplayFast.packedGroup 0 0x8003097e02640008003097e00fc06081f5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35752 : (runProg 6 (evenMask 217) (s35752,get4 s35752 0) p35752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s35752 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,Z7402,(R u1 Z8 1)⟩,⟨Z938,Z5080,Z938,Z938⟩,⟨(R u68 Z1851 68),Z5564,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6921,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3915 u91 91),Z7520,(R u68 Z173 68)⟩,⟨Z1129,Z5203,Z1129,Z1129⟩,⟨Z2162,(R (R Z5725 u103 103) u112 112),Z2162,Z2162⟩,⟨(R u57 Z2918 57),Z7037,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4350 u91 91),(R Z7694 u94 94),(R u65 Z430 65)⟩,⟨Z1316,(R Z5313 u91 91),Z1316,Z1316⟩,⟨Z2282,Z6160,Z2282,Z2282⟩,⟨(R u128 Z3085 128),Z7160,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4580,Z7838,(R u78 Z691 78)⟩,⟨Z1564,(R (R (R Z5449 u38 38) u91 91) u102 102),Z1564,Z1564⟩,⟨Z2458,Z6758,Z2458,Z2458⟩,⟨Z3413,Z7257,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,Z7429,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5111,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,(R (R (R Z5660 u38 38) u102 102) u103 103),Z1986,Z1986⟩,⟨(R u117 Z2749 117),Z6939,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4175,Z7584,(R Z249 u14 14)⟩,⟨Z1176,Z5231,Z1176,Z1176⟩,⟨Z2183,(R Z5761 u112 112),Z2183,Z2183⟩,⟨(R u121 Z2941 121),Z7069,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z490,Z4416,Z7727,Z490⟩,⟨Z1358,Z5339,Z1358,Z1358⟩,⟨Z2328,Z6484,Z2328,Z2328⟩,⟨Z3158,Z7184,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),Z4636,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5470 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u114 Z2602 114),Z6816,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3498,Z7283,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,Z7455,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5143 u103 103),Z1023,Z1023⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5678 u38 38) u102 102),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2809 53),Z6979,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4257,Z7623,(R u4 Z335 4)⟩,⟨Z1212,(R (R Z5261 u103 103) u112 112),Z1212,Z1212⟩,⟨Z2221,Z5792,Z2221,Z2221⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7097 u94 94),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4502 u38 38) u102 102),(R Z7766 u94 94),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),Z5374,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u78 Z2384 78),Z6592,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 Z3243 128),(R Z7205 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5501 u91 91),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2660 u113 113),Z6866,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3574,Z7317,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,Z7477,(R u4 Z156 4)⟩,⟨Z1088,Z5171,Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R (R Z5701 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2875,Z7006,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z373 68),Z4306,Z7656,(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,Z5835,Z2241,Z2241⟩,⟨(R u121 Z3028 121),Z7122,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4536 u103 103),Z7797,(R Z624 u14 14)⟩,⟨Z1485,(R Z5399 u112 112),Z1485,Z1485⟩,⟨(R u15 Z2414 15),Z6719,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,Z7233,Z3331,Z3331⟩⟩,⟨⟨Z885,Z4730,Z885,Z885⟩,⟨(R Z1814 u103 103),(R Z5534 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 Z2695 114),Z6902,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3601,(R Z7359 u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,Z7411,(R u1 Z12 1)⟩,⟨Z956,Z5085,Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z5570 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6925,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4134,Z7534,(R u1 Z180 1)⟩,⟨Z1137,(R Z5208 u91 91),Z1137,Z1137⟩,⟨Z2167,(R Z5731 u103 103),Z2167,Z2167⟩,⟨(R u57 Z2926 57),Z7042,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z456,(R Z4362 u91 91),Z7702,Z456⟩,⟨(R Z1336 u94 94),(R (R Z5320 u91 91) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2291 u112 112),Z6220,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u128 Z3096 128),Z7167,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4588,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1568,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1568,Z1568⟩,⟨Z2465,Z6781,Z2465,Z2465⟩,⟨Z3420,Z7262,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7434 u94 94),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z5128 u38 38) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2002,(R (R Z5664 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2753,Z6943,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z262 78),Z4190,(R Z7589 u94 94),(R u78 Z262 78)⟩,⟨Z1180,(R (R Z5248 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2187,Z5766,Z2187,Z2187⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4474 u38 38) u102 102),(R Z7737 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1367,(R (R Z5355 u38 38) u102 102),Z1367,Z1367⟩,⟨Z2342,Z6524,Z2342,Z2342⟩,⟨(R Z3180 u64 64),Z7190,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4640,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5478 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6826,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3538,Z7288,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7459,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z5153,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,(R (R Z5683 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z6986,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4266 u38 38) u102 102),Z7634,(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R Z5266 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2225,(R Z5797 u112 112),Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z7105,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4507 u38 38) u102 102),Z7779,(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),Z5381,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2402,Z6660,Z2402,Z2402⟩,⟨(R u128 Z3247 128),Z7216,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4702,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u114 Z1741 114),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2665 u113 113),Z6876,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3581,Z7330,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,Z7483,(R u68 Z161 68)⟩,⟨Z1098,(R Z5177 u112 112),Z1098,Z1098⟩,⟨Z2136,(R (R Z5705 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z2883 u64 64),Z7013,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z384,Z4312,Z7670,Z384⟩,⟨(R u121 Z1279 121),Z5289,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z5846 u112 112),Z2248,Z2248⟩,⟨(R Z3050 u91 91),Z7126,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4547 u103 103),Z7818,(R u78 Z634 78)⟩,⟨(R Z1496 u94 94),Z5417,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,Z6728,Z2418,Z2418⟩,⟨Z3351,(R Z7238 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u114 Z894 114),Z5059,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1818,(R Z5540 u103 103),Z1818,Z1818⟩,⟨Z2699,(R Z6907 u94 94),Z2699,Z2699⟩,⟨Z3620,Z7366,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7418,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R (R (R Z5090 u38 38) u91 91) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),Z5584,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6929,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4144 u38 38) u102 102),Z7558,(R u65 Z206 65)⟩,⟨Z1155,(R Z5214 u91 91),Z1155,Z1155⟩,⟨Z2174,(R (R Z5737 u103 103) u112 112),Z2174,Z2174⟩,⟨(R u121 Z2930 121),Z7050,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4374 u38 38) u102 102),Z7712,(R Z466 u14 14)⟩,⟨(R Z1340 u94 94),(R (R Z5328 u38 38) u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2316,Z6276,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7176,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4596 u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u15 Z1572 15),(R (R Z5459 u91 91) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2475 u64 64),Z6791,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3465,Z7272,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3792,Z7441,Z35⟩,⟨(R u68 Z1006 68),(R (R Z5133 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,(R (R Z5669 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6964,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z291,(R (R Z4208 u38 38) u102 102),Z7599,Z291⟩,⟨Z1189,(R (R Z5253 u38 38) u102 102),Z1189,Z1189⟩,⟨Z2198,(R Z5773 u112 112),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7079,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,(R (R Z4482 u38 38) u102 102),(R Z7754 u94 94),Z546⟩,⟨Z1398,(R (R Z5360 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2347,(R Z6553 u94 94),Z2347,Z2347⟩,⟨(R Z3209 u94 94),Z7194,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z721 15),Z4648,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u1 Z1663 1),(R Z5485 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6837,Z2623,Z2623⟩,⟨Z3546,(R Z7297 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,Z7468,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5158 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2097 57),(R (R (R Z5688 u38 38) u102 102) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2833 117),(R Z6995 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4274,Z7641,(R u4 Z352 4)⟩,⟨Z1224,(R Z5270 u112 112),Z1224,Z1224⟩,⟨Z2233,Z5811,Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7110,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4516 u103 103),Z7784,(R u68 Z586 68)⟩,⟨Z1450,Z5386,Z1450,Z1450⟩,⟨Z2406,Z6677,Z2406,Z2406⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7221,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R (R Z5525 u38 38) u102 102) u112 112),Z1765,Z1765⟩,⟨Z2674,Z6886,Z2674,Z2674⟩,⟨Z3586,Z7338,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,Z7499,(R u68 Z165 68)⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨Z2145,(R Z5713 u103 103),Z2145,Z2145⟩,⟨(R u128 Z2900 128),Z7022,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4324 u38 38) u91 91) u102 102),Z7678,(R u1 Z405 1)⟩,⟨Z1291,(R Z5294 u112 112),Z1291,Z1291⟩,⟨Z2259,(R Z5852 u112 112),Z2259,Z2259⟩,⟨Z3068,(R Z7135 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R Z651 u79 79),Z4556,Z7824,(R Z651 u79 79)⟩,⟨Z1505,(R Z5428 u91 91),Z1505,Z1505⟩,⟨Z2439,Z6736,Z2439,Z2439⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩,⟨⟨Z901,Z5068,Z901,Z901⟩,⟨(R u4 Z1828 4),Z5548,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2704 114),Z6911,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3680,Z7383,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7424 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z5101 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z6935,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4152,Z7576,(R u65 Z213 65)⟩,⟨Z1163,(R Z5220 u91 91),Z1163,Z1163⟩,⟨Z2178,Z5753,Z2178,Z2178⟩,⟨(R u121 Z2935 121),Z7062,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4394 u112 112),Z7721,(R u78 Z478 78)⟩,⟨Z1346,Z5332,Z1346,Z1346⟩,⟨Z2321,Z6336,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7180,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4620,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1588 96),(R Z5464 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6803,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R Z7448 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5137 u38 38) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2050,(R (R (R Z5673 u38 38) u102 102) u112 112),Z2050,Z2050⟩,⟨(R u117 Z2788 117),Z6974,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4248,Z7615,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R Z5257 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2215,Z5784,Z2215,Z2215⟩,⟨(R u121 Z2976 121),Z7092,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4496 u38 38) u102 102),(R Z7759 u94 94),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R Z5365 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2354,Z6581,Z2354,Z2354⟩,⟨(R Z3234 u64 64),Z7198,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4660 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1698 65),(R (R Z5490 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6853,Z2645,Z2645⟩,⟨Z3551,Z7301,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,Z7472,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z5167,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2117 121),(R (R (R Z5692 u38 38) u102 102) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2845 117),Z7002,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4294,(R Z7649 u94 94),(R u68 Z366 68)⟩,⟨Z1235,Z5277,Z1235,Z1235⟩,⟨Z2237,(R Z5819 u112 112),Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7115,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4524 u103 103),Z7789,(R u68 Z592 68)⟩,⟨Z1471,Z5393,Z1471,Z1471⟩,⟨(R u15 Z2410 15),Z6713,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7225,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4722,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5530 u38 38) u102 102),Z1794,Z1794⟩,⟨(R Z2690 u50 50),Z6895,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3594,Z7347,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,Z7510,(R u68 Z169 68)⟩,⟨Z1125,Z5198,Z1125,Z1125⟩,⟨Z2154,(R Z5717 u103 103),Z2154,Z2154⟩,⟨Z2908,Z7028,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R Z4334 u91 91),Z7685,(R u65 Z422 65)⟩,⟨Z1305,Z5305,Z1305,Z1305⟩,⟨Z2271,Z6020,Z2271,Z2271⟩,⟨(R Z3075 u64 64),Z7149,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4574,Z7833,(R u78 Z683 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5444 u38 38) u91 91) u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6750,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3376,(R Z7251 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z911,Z5074,Z911,Z911⟩,⟨(R u4 Z1836 4),Z5558,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z6915,Z2717,Z2717⟩,⟨Z3686,Z7392,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7405,(R u1 Z9 1)⟩,⟨Z940,(R Z5081 u112 112),Z940,Z940⟩,⟨(R u68 Z1853 68),Z5565,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z6922 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3970,(R Z7522 u94 94),(R u68 Z174 68)⟩,⟨Z1132,Z5204,Z1132,Z1132⟩,⟨Z2163,(R Z5728 u103 103),Z2163,Z2163⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4352 u91 91),(R Z7695 u94 94),(R u65 Z431 65)⟩,⟨Z1328,(R (R (R Z5315 u38 38) u91 91) u102 102),Z1328,Z1328⟩,⟨Z2284,(R Z6196 u94 94),Z2284,Z2284⟩,⟨(R u128 Z3090 128),Z7161,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4582,Z7840,(R u78 Z693 78)⟩,⟨(R u15 Z1565 15),(R (R (R Z5450 u38 38) u91 91) u102 102),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2459,Z6761,Z2459,Z2459⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7430,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5112,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,(R (R (R Z5661 u38 38) u102 102) u103 103),Z1995,Z1995⟩,⟨(R u117 Z2750 117),Z6940,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4178,Z7585,(R (R Z250 u14 14) u38 38)⟩,⟨Z1177,Z5233,Z1177,Z1177⟩,⟨Z2184,Z5763,Z2184,Z2184⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4418,Z7728,Z493⟩,⟨Z1363,(R (R (R Z5352 u38 38) u102 102) u103 103),Z1363,Z1363⟩,⟨Z2330,Z6500,Z2330,Z2330⟩,⟨Z3175,Z7185,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z714 15),Z4637,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5471 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 Z2605 114),Z6818,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7456,Z88⟩,⟨(R u53 Z1027 53),(R Z5144 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5679 u38 38) u102 102),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2810 53),Z6980,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4258,Z7627,(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R Z5263 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,Z5793,Z2222,Z2222⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7098,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4504 u38 38) u102 102),Z7770,(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),(R Z5375 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2393 78),Z6620,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u128 Z3244 128),Z7209,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4696,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1736 u50 50),(R Z5502 u91 91),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2661 u113 113),Z6871,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3575,Z7320,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,Z7479,(R u4 Z157 4)⟩,⟨Z1090,(R Z5173 u112 112),Z1090,Z1090⟩,⟨(R u121 Z2126 121),(R (R Z5702 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z7007,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z4308,Z7657,(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R Z5285 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z5836,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z7123,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4540 u103 103),Z7800,(R u78 Z631 78)⟩,⟨Z1487,(R Z5401 u112 112),Z1487,Z1487⟩,⟨Z2415,Z6720,Z2415,Z2415⟩,⟨Z3337,Z7234,Z3337,Z3337⟩⟩,⟨⟨(R Z888 u50 50),Z4732,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1815,(R (R Z5535 u103 103) u112 112),Z1815,Z1815⟩,⟨(R u114 Z2696 114),Z6904,(R u114 Z2696 114),(R u114 Z2696 114)⟩,⟨Z3602,Z7362,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,Z7412,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z5086,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5571 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6926,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4141 u38 38) u102 102),Z7536,(R u1 Z186 1)⟩,⟨Z1146,(R (R (R Z5210 u38 38) u91 91) u102 102),Z1146,Z1146⟩,⟨Z2169,(R (R Z5733 u103 103) u112 112),Z2169,Z2169⟩,⟨(R u57 Z2927 57),Z7044,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4364 u91 91),Z7703,(R Z461 u14 14)⟩,⟨(R Z1337 u94 94),(R Z5323 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2293 u112 112),Z6224,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3097 128),Z7168,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4590,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1569 15),(R (R Z5454 u91 91) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2467,Z6784,Z2467,Z2467⟩,⟨Z3422,Z7263,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7435,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5129 u38 38) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R (R (R Z5665 u38 38) u102 102) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2755 53),Z6944,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4196 u91 91),(R Z7593 u94 94),(R u78 Z268 78)⟩,⟨Z1181,(R (R Z5249 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2188,(R Z5769 u112 112),Z2188,Z2188⟩,⟨(R u57 Z2949 57),Z7074,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4476 u38 38) u102 102),(R Z7738 u94 94),(R Z543 u91 91)⟩,⟨Z1394,(R (R (R Z5356 u38 38) u102 102) u112 112),Z1394,Z1394⟩,⟨Z2344,(R Z6533 u94 94),Z2344,Z2344⟩,⟨(R Z3181 u64 64),Z7191,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4642,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5479 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6827,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3539,Z7290,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,Z7461,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5154,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),(R (R Z5684 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),Z6989,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4267 u38 38) u102 102),Z7637,(R u4 Z346 4)⟩,⟨Z1221,(R Z5267 u103 103),Z1221,Z1221⟩,⟨Z2226,(R Z5798 u112 112),Z2226,Z2226⟩,⟨(R u57 Z3001 57),Z7107,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4508 u38 38) u102 102),Z7780,(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),Z5382,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2403,Z6664,Z2403,Z2403⟩,⟨Z3263,(R Z7217 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4704,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u114 Z1746 114),(R (R Z5522 u38 38) u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,Z6878,Z2666,Z2666⟩,⟨Z3582,Z7332,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,Z7484,(R u68 Z162 68)⟩,⟨Z1105,Z5185,Z1105,Z1105⟩,⟨Z2137,(R (R Z5706 u38 38) u102 102),Z2137,Z2137⟩,⟨(R u128 Z2893 128),Z7016,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z7673,Z387⟩,⟨(R u121 Z1280 121),Z5290,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z5847 u112 112),Z2253,Z2253⟩,⟨Z3052,(R Z7128 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z635 78),(R Z4548 u103 103),Z7819,(R u78 Z635 78)⟩,⟨(R Z1497 u94 94),(R (R (R Z5419 u38 38) u91 91) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2419 15),Z6729,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,Z7239,Z3352,Z3352⟩⟩,⟨⟨Z895,(R (R Z5061 u38 38) u102 102),Z895,Z895⟩,⟨(R u4 Z1822 4),(R Z5541 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z6908,Z2700,Z2700⟩,⟨Z3635,Z7367,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7420,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5093 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6930,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4146 u103 103),Z7567,(R u65 Z207 65)⟩,⟨Z1156,(R (R Z5215 u91 91) u112 112),Z1156,Z1156⟩,⟨Z2175,(R Z5750 u103 103),Z2175,Z2175⟩,⟨(R u121 Z2931 121),Z7051,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4376 u38 38) u102 102),Z7715,(R u78 Z472 78)⟩,⟨Z1342,(R Z5329 u103 103),Z1342,Z1342⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7177,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4608,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1573 15),(R (R Z5460 u91 91) u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2477 u64 64),Z6798,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3467,Z7274,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,Z7442,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5134 u38 38) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R (R Z5670 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u117 Z2783 117),Z6967,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4212 u103 103),Z7601,(R u15 Z301 15)⟩,⟨Z1192,(R (R Z5254 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2210,Z5779,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z7080,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4484 u38 38) u102 102),(R Z7755 u94 94),(R u4 Z548 4)⟩,⟨Z1403,(R (R Z5361 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2348,(R Z6556 u94 94),Z2348,Z2348⟩,⟨Z3211,Z7195,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),(R Z4656 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1689 65),(R Z5486 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6842 u94 94),Z2634,Z2634⟩,⟨Z3547,Z7298,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,Z7469,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),Z5161,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2099 57),(R (R (R Z5689 u38 38) u102 102) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2834 117),(R Z6997 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4276,(R Z7643 u94 94),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),Z5273,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2234,Z5812,Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7112,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4518 u103 103),Z7785,(R u68 Z587 68)⟩,⟨Z1464,Z5389,Z1464,Z1464⟩,⟨Z2407,Z6680,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7222,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5527 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2683,Z6889,Z2683,Z2683⟩,⟨Z3589,Z7340,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,Z7501,(R u68 Z166 68)⟩,⟨Z1118,(R Z5193 u91 91),Z1118,Z1118⟩,⟨Z2147,(R Z5714 u103 103),Z2147,Z2147⟩,⟨(R u128 Z2902 128),Z7023,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4326 u91 91) u103 103),Z7679,(R u65 Z415 65)⟩,⟨Z1299,(R Z5296 u112 112),Z1299,Z1299⟩,⟨Z2264,Z5866,Z2264,Z2264⟩,⟨Z3072,Z7139,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z679 78),(R Z4564 u112 112),Z7825,(R u78 Z679 78)⟩,⟨Z1507,(R Z5429 u91 91),Z1507,Z1507⟩,⟨(R (R Z2448 u103 103) u112 112),Z6742,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨(R u114 Z903 114),Z5071,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1831 4),Z5551,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2705 114),Z6912,(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3682,Z7385,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7425,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z5103 u38 38) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2743 117),(R Z6936 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,(R Z7578 u94 94),(R u65 Z214 65)⟩,⟨Z1167,(R Z5221 u91 91),Z1167,Z1167⟩,⟨Z2180,(R Z5754 u112 112),Z2180,Z2180⟩,⟨(R u121 Z2937 121),Z7065,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4406,Z7723,(R u78 Z479 78)⟩,⟨Z1347,(R Z5333 u112 112),Z1347,Z1347⟩,⟨Z2322,Z6340,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7181,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4622 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1594,(R Z5465 u91 91),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6806,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,Z7279,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R Z7449 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5139 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u38 38),(R (R Z5675 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4250,Z7616,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R Z5258 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2216,Z5785,Z2216,Z2216⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7093,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4498 u38 38) u102 102),(R Z7760 u94 94),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),(R Z5369 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2360,Z6585,Z2360,Z2360⟩,⟨(R Z3235 u64 64),Z7199,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4662 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u65 Z1700 65),(R (R Z5492 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6854,Z2646,Z2646⟩,⟨Z3564,Z7303,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,Z7474,(R u4 Z147 4)⟩,⟨Z1070,Z5168,Z1070,Z1070⟩,⟨(R u121 Z2119 121),(R (R Z5698 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2847 117),Z7003,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4298,(R Z7650 u94 94),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5278 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z5821 u112 112),Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7116,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,(R (R Z4526 u103 103) u112 112),Z7791,Z595⟩,⟨Z1472,Z5395,Z1472,Z1472⟩,⟨(R u15 Z2411 15),Z6714,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z7227,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4724,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5531 u38 38) u102 102),Z1799,Z1799⟩,⟨(R Z2692 u50 50),Z6898,(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3595,Z7350,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,Z7513,(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),Z5199,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,(R (R Z5718 u103 103) u112 112),Z2157,Z2157⟩,⟨(R u57 Z2914 57),Z7029,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u91 91),(R Z7688 u94 94),(R u65 Z424 65)⟩,⟨Z1310,Z5308,Z1310,Z1310⟩,⟨Z2272,Z6092,Z2272,Z2272⟩,⟨(R Z3077 u64 64),Z7150,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4576,Z7834,(R u78 Z685 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R (R Z5445 u38 38) u91 91) u102 102),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6751,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3378,(R Z7253 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z917,(R (R Z5076 u38 38) u102 102),Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5559 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6917,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,Z7395,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z7408,(R u1 Z10 1)⟩,⟨Z942,Z5083,Z942,Z942⟩,⟨(R u68 Z1854 68),(R Z5567 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z6923,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z175,Z4122,(R Z7525 u94 94),Z175⟩,⟨Z1134,Z5206,Z1134,Z1134⟩,⟨Z2164,(R Z5729 u103 103),Z2164,Z2164⟩,⟨(R u57 Z2921 57),Z7040,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R Z4354 u91 91),Z7699,Z436⟩,⟨Z1329,(R (R Z5316 u91 91) u103 103),Z1329,Z1329⟩,⟨(R Z2289 u112 112),Z6212,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u128 Z3091 128),Z7164,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4584,Z7843,(R u78 Z696 78)⟩,⟨Z1566,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1566,Z1566⟩,⟨Z2461,Z6762,Z2461,Z2461⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7431,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,(R (R (R Z5662 u38 38) u102 102) u103 103),Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z6941,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4182,Z7586,(R (R Z254 u14 14) u38 38)⟩,⟨Z1178,Z5234,Z1178,Z1178⟩,⟨Z2185,Z5764,Z2185,Z2185⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7071,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4470 u38 38) u102 102) u103 103),Z7730,(R u15 Z512 15)⟩,⟨Z1364,(R (R Z5353 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2334,Z6501,Z2334,Z2334⟩,⟨Z3178,Z7186,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z715 15),Z4638,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5472 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6820,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3531,Z7285,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,Z7457,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5149,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z5680 u38 38) u102 102) u112 112),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u53 Z2817 53),(R Z6982 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4259,Z7630,(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R Z5264 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2223,Z5794,Z2223,Z2223⟩,⟨(R u121 Z2982 121),Z7101,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4505 u38 38) u102 102),Z7776,(R u4 Z566 4)⟩,⟨Z1435,Z5378,Z1435,Z1435⟩,⟨(R (R Z2395 u102 102) u112 112),Z6644,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u128 Z3245 128),Z7212,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4698,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5506 u91 91),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2662 u113 113),Z6872,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3578,Z7323,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,Z7480,(R u4 Z158 4)⟩,⟨Z1091,(R Z5174 u112 112),Z1091,Z1091⟩,⟨(R u121 Z2128 121),(R (R Z5703 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),Z7009,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,Z7658,(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z5287,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z5837,Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z7124,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4542 u103 103),Z7805,(R u78 Z632 78)⟩,⟨Z1490,(R Z5402 u112 112),Z1490,Z1490⟩,⟨(R u15 Z2416 15),Z6722,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩,⟨⟨Z891,Z5057,Z891,Z891⟩,⟨(R Z1816 u103 103),(R Z5538 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2697,Z6905,Z2697,Z2697⟩,⟨Z3603,Z7364,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7414,(R u1 Z14 1)⟩,⟨Z966,Z5087,Z966,Z966⟩,⟨(R u68 Z1862 68),Z5582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6927,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4142 u38 38) u102 102),Z7549,(R u1 Z187 1)⟩,⟨Z1151,(R (R Z5211 u91 91) u103 103),Z1151,Z1151⟩,⟨Z2171,(R (R Z5734 u103 103) u112 112),Z2171,Z2171⟩,⟨(R u57 Z2928 57),Z7047,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4366 u91 91),Z7707,(R Z462 u14 14)⟩,⟨Z1338,(R Z5325 u91 91),Z1338,Z1338⟩,⟨(R Z2294 u112 112),(R Z6256 u94 94),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3098,Z7170,Z3098,Z3098⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4592,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1570 15),(R (R Z5456 u91 91) u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2469,Z6787,Z2469,Z2469⟩,⟨Z3441,Z7266,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7438,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z5130 u38 38) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R (R Z5667 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6956,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4198,(R Z7594 u94 94),(R Z277 u102 102)⟩,⟨Z1182,(R (R Z5250 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2189,(R Z5770 u112 112),Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z7076,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4478 u38 38) u102 102),(R Z7745 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1396,(R (R Z5358 u38 38) u102 102),Z1396,Z1396⟩,⟨Z2345,(R Z6536 u94 94),Z2345,Z2345⟩,⟨(R Z3182 u64 64),(R Z7192 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4644,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5480 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6833,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3540,Z7295,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7462,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5155,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),(R (R Z5685 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),Z6990,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4268 u38 38) u102 102),Z7638,(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),Z5268,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2230,(R Z5800 u112 112),Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z7108 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4510 u38 38) u102 102),Z7782,(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),(R Z5383 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2404,Z6673,Z2404,Z2404⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7218,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z811,Z4706,Z811,Z811⟩,⟨(R u114 Z1752 114),(R (R Z5523 u38 38) u102 102),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2671,Z6884,Z2671,Z2671⟩,⟨Z3583,Z7334,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,Z7486,(R u68 Z163 68)⟩,⟨Z1108,Z5188,Z1108,Z1108⟩,⟨Z2140,(R (R Z5707 u38 38) u102 102),Z2140,Z2140⟩,⟨(R u128 Z2894 128),Z7018,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u91 91),Z7675,(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z5291,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2254,(R Z5848 u112 112),Z2254,Z2254⟩,⟨Z3066,(R Z7131 u94 94),Z3066,Z3066⟩⟩,⟨⟨Z644,(R Z4552 u103 103),Z7820,Z644⟩,⟨(R Z1498 u94 94),(R (R Z5420 u91 91) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2420 15),Z6733,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩,⟨⟨(R u114 Z897 114),Z5065,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1825 4),(R Z5544 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z6909,Z2701,Z2701⟩,⟨Z3637,Z7368,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7421,(R u65 Z21 65)⟩,⟨Z970,(R (R Z5095 u91 91) u112 112),Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z6933,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4148 u103 103),Z7574,(R u65 Z208 65)⟩,⟨Z1160,(R Z5217 u91 91),Z1160,Z1160⟩,⟨Z2176,(R Z5751 u103 103),Z2176,Z2176⟩,⟨(R u121 Z2933 121),Z7053,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4380 u103 103),Z7718,(R u78 Z473 78)⟩,⟨Z1343,Z5330,Z1343,Z1343⟩,⟨Z2319,Z6284,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7178 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4612,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1581 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2478 u64 64),Z6799,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,Z7275,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R Z7444 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5135 u38 38) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2040,(R (R Z5671 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6968,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z310,(R Z4228 u112 112),Z7602,Z310⟩,⟨Z1195,(R (R Z5255 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2212,Z5781,Z2212,Z2212⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7086,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4486 u38 38) u102 102) u112 112),(R Z7756 u94 94),(R u4 Z551 4)⟩,⟨Z1404,(R (R Z5362 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2349,(R Z6560 u94 94),Z2349,Z2349⟩,⟨(R Z3232 u64 64),Z7196,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4658 u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1692 65),(R Z5487 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6845 u94 94),Z2635,Z2635⟩,⟨Z3548,Z7299,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,Z7470,(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),Z5164,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2112 121),(R (R (R Z5690 u38 38) u102 102) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2836 117),(R Z6998 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4282,(R Z7646 u94 94),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),Z5274,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z7113,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4520 u103 103),Z7787,(R u68 Z589 68)⟩,⟨Z1469,(R Z5390 u112 112),Z1469,Z1469⟩,⟨(R u15 Z2408 15),Z6692,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7223,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5528 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2684,(R Z6891 u94 94),Z2684,Z2684⟩,⟨Z3591,Z7341,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R Z7502 u94 94),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),(R (R Z5196 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2149,(R Z5715 u103 103),Z2149,Z2149⟩,⟨(R u128 Z2903 128),Z7024,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4328 u91 91) u103 103),Z7680,(R u65 Z418 65)⟩,⟨Z1300,(R Z5297 u112 112),Z1300,Z1300⟩,⟨Z2266,Z5871,Z2266,Z2266⟩,⟨(R Z3073 u64 64),Z7142,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4570,Z7827,(R u78 Z680 78)⟩,⟨Z1509,(R Z5430 u91 91),Z1509,Z1509⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6745,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩,⟨⟨(R u114 Z905 114),Z5072,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1833 4),(R Z5552 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2706 114),Z6913,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3683,Z7386,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7426,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5107,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,(R (R (R Z5658 u38 38) u102 102) u103 103),Z1982,Z1982⟩,⟨(R u117 Z2744 117),Z6937,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4162 u112 112),Z7579,(R u65 Z218 65)⟩,⟨Z1172,(R (R Z5223 u38 38) u102 102),Z1172,Z1172⟩,⟨Z2181,Z5756,Z2181,Z2181⟩,⟨(R u121 Z2938 121),Z7066,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z482,Z4410,Z7724,Z482⟩,⟨Z1349,Z5336,Z1349,Z1349⟩,⟨Z2323,Z6392,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7182,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4624 u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5466 u91 91) u112 112),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u114 Z2598 114),Z6809,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3491,Z7280,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R Z7450 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5140 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5676 u38 38) u102 102),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2807 53),Z6977,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4254 u91 91),Z7620,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R Z5259 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2217,Z5788,Z2217,Z2217⟩,⟨(R u121 Z2978 121),Z7095,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4499 u38 38) u102 102),(R Z7761 u94 94),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),(R Z5371 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2380,Z6588,Z2380,Z2380⟩,⟨Z3237,Z7200,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z729 15),(R Z4668 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1706 u113 113),(R (R Z5493 u91 91) u112 112),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2649,Z6857,Z2649,Z2649⟩,⟨Z3566,Z7304,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3862,Z7475,(R u4 Z153 4)⟩,⟨Z1076,Z5169,Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R (R Z5699 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2857 u103 103),Z7004,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z371 68),Z4299,Z7654,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5281,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z5822 u112 112),Z2239,Z2239⟩,⟨(R u121 Z3026 121),Z7119,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R (R Z4528 u103 103) u112 112),Z7792,Z599⟩,⟨Z1473,Z5396,Z1473,Z1473⟩,⟨Z2412,Z6716,Z2412,Z2412⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨(R Z859 u113 113),Z4726,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1805,(R Z5532 u103 103),Z1805,Z1805⟩,⟨(R u114 Z2693 114),Z6899,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3596,Z7351,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,Z7516,(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),Z5200,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2158,(R Z5721 u103 103),Z2158,Z2158⟩,⟨(R u57 Z2916 57),Z7031,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4342 u91 91) u112 112),(R Z7691 u94 94),(R u65 Z427 65)⟩,⟨Z1311,Z5310,Z1311,Z1311⟩,⟨Z2276,Z6136,Z2276,Z2276⟩,⟨(R Z3078 u64 64),Z7155,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4578,Z7835,(R u78 Z687 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5446 u38 38) u91 91) u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2455,Z6752,Z2455,Z2455⟩,⟨Z3380,(R Z7254 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z932,(R Z5077 u103 103),Z932,Z932⟩,⟨(R u4 Z1838 4),Z5562,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6919,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,Z7399,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,Z7409,(R u1 Z11 1)⟩,⟨Z950,Z5084,Z950,Z950⟩,⟨(R u68 Z1857 68),(R Z5568 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6924,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4130 u91 91),(R Z7528 u94 94),(R u1 Z176 1)⟩,⟨Z1135,Z5207,Z1135,Z1135⟩,⟨Z2166,(R Z5730 u103 103),Z2166,Z2166⟩,⟨(R u57 Z2922 57),Z7041,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4358 u91 91),Z7701,Z440⟩,⟨(R Z1335 u94 94),(R Z5317 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2290 u112 112),Z6213,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u128 Z3095 128),Z7165,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4586,Z7849,(R (R u78 Z699 78) u94 94)⟩,⟨(R u15 Z1567 15),(R (R (R Z5452 u38 38) u91 91) u102 102),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2463,Z6767,Z2463,Z2463⟩,⟨Z3418,Z7261,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7432,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,(R (R Z5663 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6942,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4186,(R Z7588 u94 94),(R u78 Z256 78)⟩,⟨Z1179,(R (R (R Z5247 u38 38) u102 102) u103 103),Z1179,Z1179⟩,⟨Z2186,Z5765,Z2186,Z2186⟩,⟨Z2946,(R Z7072 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z517,(R (R (R Z4472 u38 38) u102 102) u103 103),(R Z7735 u94 94),Z517⟩,⟨Z1365,(R (R Z5354 u38 38) u102 102),Z1365,Z1365⟩,⟨Z2336,Z6512,Z2336,Z2336⟩,⟨(R Z3179 u64 64),Z7189,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4639,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),(R Z5476 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6823,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3536,Z7287,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3831,Z7458,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5150 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5682 u38 38) u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u53 Z2818 53),Z6983,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4265 u38 38) u102 102),(R Z7633 u94 94),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R Z5265 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2224,Z5795,Z2224,Z2224⟩,⟨Z2999,Z7104,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4506 u38 38) u102 102),Z7778,(R u68 Z574 68)⟩,⟨Z1436,Z5380,Z1436,Z1436⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,⟨(R u128 Z3246 128),Z7215,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4700,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1740,(R Z5508 u91 91),Z1740,Z1740⟩,⟨(R Z2663 u113 113),Z6875,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3579,Z7329,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,Z7481,(R u68 Z160 68)⟩,⟨Z1093,(R Z5176 u112 112),Z1093,Z1093⟩,⟨Z2131,(R (R Z5704 u38 38) u102 102),Z2131,Z2131⟩,⟨(R Z2881 u64 64),Z7010,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,Z7661,(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z5288,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z5845 u112 112),Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7125,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4544 u103 103),Z7812,(R u78 Z633 78)⟩,⟨(R Z1495 u94 94),Z5413,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2417 15),Z6725,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3341,Z7236,Z3341,Z3341⟩⟩,⟨⟨Z892,(R Z5058 u91 91),Z892,Z892⟩,⟨(R Z1817 u103 103),(R Z5539 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2698,Z6906,Z2698,Z2698⟩,⟨Z3613,Z7365,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z7417,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5088 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),Z5583,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6928,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4143 u38 38) u102 102),Z7554,(R u65 Z202 65)⟩,⟨Z1153,(R Z5213 u91 91),Z1153,Z1153⟩,⟨Z2173,(R (R Z5736 u103 103) u112 112),Z2173,Z2173⟩,⟨(R u57 Z2929 57),Z7048,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4368 u91 91),Z7708,(R Z465 u14 14)⟩,⟨(R Z1339 u94 94),(R Z5326 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3102,Z7173,Z3102,Z3102⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4594 u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1571,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1571,Z1571⟩,⟨Z2472,Z6790,Z2472,Z2472⟩,⟨Z3462,Z7269,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3791,Z7439,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5131 u38 38) u102 102) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2035,(R (R Z5668 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u53 Z2762 53),Z6962,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,(R (R Z4206 u38 38) u102 102),(R Z7595 u94 94),Z281⟩,⟨Z1186,(R (R (R Z5251 u38 38) u102 102) u112 112),Z1186,Z1186⟩,⟨Z2196,(R Z5772 u112 112),Z2196,Z2196⟩,⟨(R u57 Z2952 57),Z7077,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4480 u38 38) u102 102),(R Z7748 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,(R (R Z5359 u38 38) u102 102),Z1397,Z1397⟩,⟨Z2346,(R Z6549 u94 94),Z2346,Z2346⟩,⟨Z3183,Z7193,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z720 15),Z4646,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5481 u91 91) u112 112),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2613,Z6836,Z2613,Z2613⟩,⟨Z3543,Z7296,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,Z7466,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5157,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R (R Z5686 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2822 53),(R Z6992 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4270 u103 103),Z7640,(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),Z5269,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2232,(R Z5801 u112 112),Z2232,Z2232⟩,⟨(R u57 Z3003 57),Z7109,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4512 u38 38) u102 102),Z7783,(R u68 Z583 68)⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨(R u15 Z2405 15),Z6676,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3295 128),Z7219,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u102 102),(R (R Z5524 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2672,Z6885,Z2672,Z2672⟩,⟨Z3585,Z7337,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,Z7490,(R u68 Z164 68)⟩,⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z2143,(R Z5712 u103 103),Z2143,Z2143⟩,⟨(R u128 Z2899 128),Z7019,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4322 u38 38) u91 91) u102 102),Z7676,(R u1 Z392 1)⟩,⟨Z1288,(R Z5293 u112 112),Z1288,Z1288⟩,⟨Z2256,(R Z5849 u112 112),Z2256,Z2256⟩,⟨Z3067,(R Z7134 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z645,Z4554,Z7821,Z645⟩,⟨Z1499,(R (R Z5424 u91 91) u112 112),Z1499,Z1499⟩,⟨(R u15 Z2421 15),Z6734,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩,⟨⟨(R u114 Z899 114),(R Z5066 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1827 4),Z5547,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2703 114),Z6910,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3641,Z7377,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7423,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z5100 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6934,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4150,Z7575,(R u65 Z212 65)⟩,⟨Z1161,(R Z5219 u91 91),Z1161,Z1161⟩,⟨Z2177,(R Z5752 u103 103),Z2177,Z2177⟩,⟨(R u121 Z2934 121),Z7056,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z476,Z4384,Z7720,Z476⟩,⟨Z1344,Z5331,Z1344,Z1344⟩,⟨Z2320,Z6328,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7179,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4616,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1583 96),(R (R Z5463 u91 91) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2479 u64 64),Z6800,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,Z7276,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R Z7447 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5136 u38 38) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2047,(R (R Z5672 u38 38) u102 102),Z2047,Z2047⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6973,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4242,Z7603,(R Z328 u79 79)⟩,⟨Z1198,(R (R Z5256 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2214,Z5783,Z2214,Z2214⟩,⟨(R u121 Z2975 121),Z7089,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4488 u38 38) u102 102) u112 112),(R Z7757 u94 94),(R u4 Z554 4)⟩,⟨Z1409,(R Z5364 u103 103),Z1409,Z1409⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨(R Z3233 u64 64),Z7197,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4659 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1694 65),(R (R Z5489 u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6851,Z2639,Z2639⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,Z7471,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z5165 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2115 121),(R (R (R Z5691 u38 38) u102 102) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2843 117),Z7001,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4286 u112 112),(R Z7648 u94 94),(R u68 Z365 68)⟩,⟨Z1231,Z5275,Z1231,Z1231⟩,⟨Z2236,(R Z5818 u112 112),Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7114,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4522 u103 103),Z7788,(R u68 Z590 68)⟩,⟨Z1470,Z5392,Z1470,Z1470⟩,⟨Z2409,Z6704,Z2409,Z2409⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7224,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1793,(R (R Z5529 u38 38) u102 102),Z1793,Z1793⟩,⟨(R Z2689 u50 50),Z6892,(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3593,Z7344,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,Z7509,(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),(R Z5197 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z5716 u103 103),Z2151,Z2151⟩,⟨(R u128 Z2905 128),Z7025,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4330 u91 91),Z7682,(R u65 Z421 65)⟩,⟨Z1302,Z5303,Z1302,Z1302⟩,⟨Z2270,Z5872,Z2270,Z2270⟩,⟨(R Z3074 u64 64),Z7143,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4572,Z7830,(R u78 Z682 78)⟩,⟨Z1518,(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),Z1518,Z1518⟩,⟨(R (R Z2450 u79 79) u112 112),Z6746,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3375,(R Z7248 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u114 Z908 114),(R Z5073 u91 91),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2707 114),Z6914,(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3684,Z7389,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7428,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z5108 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R (R (R Z5659 u38 38) u102 102) u103 103),Z1984,Z1984⟩,⟨(R u117 Z2745 117),Z6938,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4164 u112 112),Z7582,(R u65 Z219 65)⟩,⟨Z1174,(R Z5228 u112 112),Z1174,Z1174⟩,⟨Z2182,Z5757,Z2182,Z2182⟩,⟨(R u121 Z2940 121),Z7068,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z485 78),Z4414,Z7725,(R u78 Z485 78)⟩,⟨Z1350,Z5338,Z1350,Z1350⟩,⟨Z2325,Z6440,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7183,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4632,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1638 96),(R Z5469 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u114 Z2599 114),Z6815,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3495,Z7281,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R Z7451 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R (R Z5141 u103 103) u112 112),Z1018,Z1018⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5677 u38 38) u102 102),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2808 53),Z6978,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4256 u91 91),Z7621,Z334⟩,⟨(R u96 Z1210 96),(R Z5260 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2220,(R Z5789 u112 112),Z2220,Z2220⟩,⟨(R u121 Z2979 121),Z7096,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4500 u38 38) u102 102),(R Z7763 u94 94),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),(R Z5372 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2381 78),Z6589,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u128 Z3242 128),Z7204,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5500 u91 91),Z1712,Z1712⟩,⟨Z2658,Z6860,Z2658,Z2658⟩,⟨Z3572,Z7305,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3863,Z7476,(R u4 Z154 4)⟩,⟨Z1087,Z5170,Z1087,Z1087⟩,⟨(R u121 Z2123 121),(R (R Z5700 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z7005,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z372 68),Z4302,Z7655,(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5282,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z5829,Z2240,Z2240⟩,⟨(R u121 Z3027 121),Z7120,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4534 u103 103),Z7794,(R u15 Z615 15)⟩,⟨Z1484,(R Z5398 u112 112),Z1484,Z1484⟩,⟨Z2413,Z6718,Z2413,Z2413⟩,⟨Z3321,Z7232,Z3321,Z3321⟩⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨(R Z1813 u103 103),(R Z5533 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 Z2694 114),Z6901,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3599,(R Z7353 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,Z7519,(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),(R Z5201 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2159,(R Z5724 u103 103),Z2159,Z2159⟩,⟨(R u57 Z2917 57),Z7034,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4344 u91 91) u112 112),(R Z7693 u94 94),(R u65 Z428 65)⟩,⟨Z1312,Z5312,Z1312,Z1312⟩,⟨Z2278,Z6148,Z2278,Z2278⟩,⟨(R u128 Z3084 128),Z7158,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4579,Z7837,(R u78 Z689 78)⟩,⟨Z1553,(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),Z1553,Z1553⟩,⟨Z2456,Z6755,Z2456,Z2456⟩,⟨Z3412,(R Z7255 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z935,Z5079,Z935,Z935⟩,⟨(R u68 Z1848 68),Z5563,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6920,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,Z7400,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35752 ok35752)
