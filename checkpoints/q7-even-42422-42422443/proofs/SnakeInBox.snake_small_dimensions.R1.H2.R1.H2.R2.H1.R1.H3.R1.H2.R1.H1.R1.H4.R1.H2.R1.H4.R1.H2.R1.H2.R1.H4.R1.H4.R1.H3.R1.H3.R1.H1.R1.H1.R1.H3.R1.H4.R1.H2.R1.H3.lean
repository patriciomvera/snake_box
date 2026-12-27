import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s29604 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 82473304375316) (lf 90117)) (node (lf 88521290481808) (lf 1026933971449659397) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 783720899202629676) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 131948912263252) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3187075) (lf 8117423158830949711894) (lf 9597722763)) (node (lf 3959808043) (lf 86867055984668) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 1026916379263418414) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1022413882368851988) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 783713205641134110) (lf 91270471270436) (lf 12013707411)) (node (lf 97318524526737) (lf 1080966172666970140) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1135006070466101300) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1022431477373730878) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 98961684070405) (lf 8117540284307098763344) (lf 102264984453258)) (node (lf 1126002723126591642) (lf 8486285987109820284958) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1761439) (lf 1144016568389894202) (lf 1761439) (lf 1761439)) (node (lf 3326217) (lf 104463000387596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3359063) (lf 7674566191972782178324) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 138547525812308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1135001672419295276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 8855473100950141190230) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 86870478536709) (lf 7969714100451206758426) (lf 774698310208405636)) (node (lf 3020201997) (lf 94564040146972) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132620) (lf 927837186790375470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 16845553686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 1035914784774340638) (lf 7674737338654227218470) (lf 810731505810817156)) (node (lf 3691405347) (lf 1080977167783411740) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788950) (lf 1135019264605519926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023655) (lf 15235481688) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521677) (lf 8926167094) (lf 51129505521677) (lf 51129505521677)) (node (lf 1024029) (lf 1134993975837900830) (lf 1024029) (lf 1024029)) (node (lf 14832771233) (lf 8855473085556978401338) (lf 14832771233) (lf 14832771233)) (node (lf 3227927) (lf 5903633721598635327502) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3539291) (lf 8117450179329202356244) (lf 188423)) (node (lf 88859811084653856798556166) (lf 138546787336197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 927836087278747692) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 9372081028500401651824) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 112155286536197) (lf 114359544709146) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 1135002771930857500) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 1080962874132054068) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919390896) (lf 1044959918857977888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1677910037) (lf 94566926155820) (lf 8117450199120411656248) (lf 1677910037)) (node (lf 134702591025317) (lf 125351037190172) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 131948912263222) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 7674512144379207122956) (lf 2056315) (lf 2056315))) (node (node (lf 34636696838159) (lf 1026922978548154426) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 8486421095098641645598) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076771388835266596) (lf 1144026463994544204) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 6493974567954688507918) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3457387) (lf 84672461881366) (lf 1187973)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1080958476085837868) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 15234859020) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 125351036682245) (lf 8117423164328507850784) (lf 10805715087)) (node (lf 131404458745999) (lf 113254932594716) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 927840484922605620) (lf 16174948559) (lf 16174948559)) (node (lf 2056439) (lf 1022424878693253158) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 837765197128482862) (lf 8117459212916736180292) (lf 12416458905)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388194831515674) (lf 8855355991966666555450) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 6125039685380314759180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 112159246467148) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196232862) (lf 1080950779504443422) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 8855401038958056620110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 7969849201842958352398) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 7305604288900155785236) (lf 155659)) (node (lf 11476967587) (lf 1135020364721520718) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 810742494550982700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 1144039658134208596) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 3416479) (lf 8117504223624242528278) (lf 10403045515)) (node (lf 12550774955) (lf 1035914782559158300) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 7600896323561772761134) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 1022425976996937748) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 837756401035460638) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 132503030833321) (lf 112155823800348) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 9372026952319524274228) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 15235317828) (lf 2007221) (lf 2007221))) (node (node (lf 2214830107) (lf 1035926877187244037) (lf 127558113624156) (lf 2214830107)) (node (lf 483357) (lf 6862999530218191224862) (lf 483357) (lf 483357)) (node (lf 14430101663) (lf 8855401027962940342330) (lf 14430101663) (lf 14430101663)) (node (lf 3260685) (lf 8117459182130410602508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3490135) (lf 87970862596116) (lf 1597587)) (node (lf 125906229436579) (lf 1026938369496236037) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 8412553061706957799468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1035953265466703962) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 86870478536732) (lf 91269800181786) (lf 918828891648401540)) (node (lf 130304007577765) (lf 1144008871808172060) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139599) (lf 95663552102446) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488242360368) (lf 1022438072027676698) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47830836387863) (lf 1144001175697211422) (lf 8117423173124600873008) (lf 47830836387863)) (node (lf 12148170899) (lf 6040485916) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 1135020364117164086) (lf 14564384967) (lf 14564384967)) (node (lf 16577798361) (lf 15571116136) (lf 16577798361) (lf 16577798361))) (node (node (lf 6241361941) (lf 125353251864630) (lf 6241361941) (lf 6241361941)) (node (lf 8388976669) (lf 837756397747126302) (lf 8388976669) (lf 8388976669)) (node (lf 843875) (lf 9372026955618059157562) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 7305586271203111387150) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3391845) (lf 8117504222524730900500) (lf 1237127)) (node (lf 8486285992611741450374) (lf 1035953265466703877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9371873825534146887724) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022401787203895308) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 113258623778844) (lf 6789140497428692369440) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 918833285130780700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 837768492777685044) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 1022408385884373028) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 1026915281966759980) (lf 8117450202418946539582) (lf 2214797333)) (node (lf 1098979476296319124) (lf 139646433181724) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549287205854838808) (lf 1135032458745249846) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 5903633720499123699724) (lf 1007675) (lf 1007675))) (node (node (lf 10551816850382935736334) (lf 1080966174076698682) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705583) (lf 8855364983772758523934) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 1026932871938129996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440943) (lf 7969714093854136991758) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253521) (lf 3441009) (lf 7674566193072293806102) (lf 1253521)) (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 8855464070661142249516) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 1022405085873045518) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 131948911755269) (lf 7674728328156437577760) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 125351036895260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 9298086853637220974644) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 1044959919260631078) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 95666437832750) (lf 114362363281476) (lf 32437673631771)) (node (lf 11511025036863824265240) (lf 774706003366477854) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398294557) (lf 7896134307331279798330) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114783935) (lf 7231844329804901122060) (lf 17114783935) (lf 17114783935))) (node (node (lf 105014031999119) (lf 1035940071326973957) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228259873) (lf 9298185920734395400222) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 8855464089352839921742) (lf 1908841) (lf 1908841)) (node (lf 3244349) (lf 8117459183229922230286) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 84672327663636) (lf 1138821)) (node (lf 8338730055520019054755) (lf 125351037140997) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 7896017206044386557996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855486620552901755048) (lf 1144046255204073556) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 3359103) (lf 127553416003606) (lf 13624369291)) (node (lf 11745452171) (lf 783720896249823260) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 8412553062806469427246) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 16845537300) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 86870344761374) (lf 7305703377987562766374) (lf 1220629)) (node (lf 8855234388183685070992) (lf 1080976068271767580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 963872580610506806) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1022438074980466758) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 1135006071070359604) (lf 51129237069845) (lf 51129237069845)) (node (lf 3959791645) (lf 8855247890182446678046) (lf 3959791645) (lf 3959791645)) (node (lf 1810649) (lf 1035930175722438714) (lf 1810649) (lf 1810649)) (node (lf 3260687) (lf 8117540246923703418892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3227993) (lf 8117315071340380995604) (lf 172037)) (node (lf 6641602578041397330052) (lf 1144031962157006934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 918828887621337132) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 1135039055815114842) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 95666571690012) (lf 101165404979226) (lf 81604190059559036492267526)) (node (lf 1062946280693907620) (lf 918829986595848220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920480632667160590) (lf 9298122879135705120814) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507191877809) (lf 1022407286104293408) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517438318590189256710) (lf 810742499852582956) (lf 8117459201921619902512) (lf 84023517438318590189256710)) (node (lf 3825639461) (lf 138546787287068) (lf 3825639461) (lf 3825639461)) (node (lf 14430134471) (lf 138546787287094) (lf 14430134471) (lf 14430134471)) (node (lf 16443580601) (lf 8117206980551277395980) (lf 16443580601) (lf 16443580601))) (node (node (lf 18144022454287) (lf 131950321729590) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341807) (lf 8486340030305348829214) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 927853679464792140) (lf 1859747) (lf 1859747)) (node (lf 3522847) (lf 5903651735997144842254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 335889) (lf 3359079) (lf 120956211920916) (lf 335889)) (node (lf 1384489) (lf 1135032458745249797) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1080958476085788716) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1022418279878557708) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 5637373959) (lf 91270202834976) (lf 5435957263)) (node (lf 97318524510351) (lf 98962086723612) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 9371783757939645825076) (lf 62127843434513) (lf 62127843434513)) (node (lf 811091) (lf 1022431475628900388) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 1080958477629521964) (lf 108864402407486) (lf 5973155865)) (node (lf 31339772796951) (lf 1144039658134208540) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777865) (lf 1135039055815114806) (lf 1777865) (lf 1777865)) (node (lf 2072701) (lf 6125012663782550487052) (lf 2072701) (lf 2072701))) (node (node (lf 10805829787) (lf 1144016568860000314) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672799) (lf 86867459080222) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 9298194953222417596492) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7305658328797149446158) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3359091) (lf 7010510428015306260502) (lf 1646745)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 9298239971626505338924) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298240007367613317292) (lf 1022431474152505358) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14027202705) (lf 138546786828293) (lf 108862389141536) (lf 14027202705)) (node (lf 3288719405) (lf 139646432886812) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 1080962874132299828) (lf 16174948553) (lf 16174948553)) (node (lf 1859763) (lf 1022431476434206768) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 1135002771930857477) (lf 120959433146436) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9297933719155262193694) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 8855364999165921312826) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 8117288045344570212364) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 1135019264605519877) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3825606689) (lf 9371981904228622581790) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227529) (lf 9372081009808703979598) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 118756785979406) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 6789122476433113088020) (lf 1138823)) (node (lf 55528894341157) (lf 126452897726548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 9297969755648862617644) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 1135024762163773526) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 7010483408616565243930) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 918828887084204060) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629901) (lf 7600977388355065577518) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 1022421579084578838) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840614172431630340) (lf 86870479028254) (lf 101166210285606) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 963883575726948380) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1135009369000722486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 1022438075651555408) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 102263507337270) (lf 18143888187405) (lf 18143888187405)) (node (lf 434205) (lf 86867056181278) (lf 434205) (lf 434205)) (node (lf 1777825) (lf 8486529196882861523002) (lf 1777825) (lf 1777825)) (node (lf 3277077) (lf 5903624714399380570126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3391835) (lf 101165002326036) (lf 1220741)) (node (lf 1368103) (lf 126450683035653) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8855355984270085161004) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 9372026978707803340900) (lf 1958091) (lf 1958091))) (node (node (lf 96217938911371) (lf 9060139036) (lf 8117450182627737239578) (lf 96217938911371)) (node (lf 1062946280693858444) (lf 95663551791132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 9298239972726016966702) (lf 14027448519) (lf 14027448519)) (node (lf 132506789224625) (lf 1022421579755667488) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963853893275631750) (lf 918828887084204037) (lf 8560280138883256778800) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 1035945568885194780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430036119) (lf 1080981565829988406) (lf 14430036119) (lf 14430036119)) (node (lf 135256306679992) (lf 6124985642184786214924) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 34636831121423) (lf 139647037456438) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228309023) (lf 7600977379558972555294) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076773038304280644) (lf 963882476215369804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 7674539167076483022862) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3506535) (lf 7010456384819777716246) (lf 1187975)) (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 8855401020266358947884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1022431474018287628) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 117656804573212) (lf 8117396142730743578656) (lf 3288604689)) (node (lf 131404458762415) (lf 1135006070465789980) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 8486421107193269551156) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 16845668388) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1144008872278605868) (lf 118760007204926) (lf 14563877015)) (node (lf 30239992635415) (lf 1135039055815114780) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374922) (lf 918836584202731578) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105000128732) (lf 7674539165976971395084) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10805829775) (lf 112159112200268) (lf 10805829775) (lf 10805829775)) (node (lf 140200551768223) (lf 8855401012569777553438) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 113255738146894) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522871) (lf 8117360104038119899150) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006739467) (lf 3506547) (lf 8117360108436166410262) (lf 1006739467)) (node (lf 15637881001) (lf 86865042718748) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 7527082325669036064814) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1022399588717477908) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 139646903238684) (lf 8117540257918819696672) (lf 3422724115)) (node (lf 7583703087) (lf 963872580610506780) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 8855401024664405458996) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 16845766704) (lf 8389566565) (lf 8389566565))) (node (node (lf 837756402512576650) (lf 98964972421172) (lf 8117540278809540624454) (lf 837756402512576650)) (node (lf 105015911211163) (lf 7600842271570151194654) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353229) (lf 102260621869114) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7231916387398939181068) (lf 3211529) (lf 3211529))) (node (node (lf 2214846481) (lf 1144026464598868044) (lf 2214846481) (lf 2214846481)) (node (lf 13356277955) (lf 6862972516317008347180) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 1135024762163740756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 5903633724897170210836) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 5903651739295679725588) (lf 155653)) (node (lf 2617548835) (lf 1026933973664432206) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8412499018511429255212) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 138546787336276) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403029131) (lf 3219847) (lf 104463671476246) (lf 10403029131)) (node (lf 3959775243) (lf 963857187447488540) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301387) (lf 1135002771930923054) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 1022418280415428628) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 810734803271188510) (lf 7010555471708161441828) (lf 14161191059)) (node (lf 132503030849709) (lf 1135009369000722460) (lf 132503030849709) (lf 132503030849709)) (node (lf 117661905731730) (lf 1144013269855060020) (lf 117661905731730) (lf 117661905731730)) (node (lf 7852433461) (lf 1130524465500487742) (lf 7852433461) (lf 7852433461))) (node (node (lf 837756402512576650) (lf 98964972666932) (lf 120960238452816) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 8855220868584682405918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089167) (lf 963872580879171642) (lf 2089167) (lf 2089167)) (node (lf 3178765) (lf 7305793435686459179020) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7969714097152671875092) (lf 1335435)) (node (lf 88255274414894044227608580) (lf 139646903238740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 7527109346167288709164) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 9298194958719975735382) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 9060139013) (lf 8117288053041151606810) (lf 918813498284261508)) (node (lf 97318390292645) (lf 1026915279751708700) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 8412643134799017001006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 1022405086678351898) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 1080950781048127518) (lf 120957419880486) (lf 98966046916740)) (node (lf 92484965266054652776169490) (lf 1135020364117164060) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104419007622332438) (lf 113255335444534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 16846094424) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 117656804573238) (lf 6241394717) (lf 6241394717)) (node (lf 3557138461) (lf 1144001175226859550) (lf 3557138461) (lf 3557138461)) (node (lf 14564335777) (lf 9298194943326812946490) (lf 14564335777) (lf 14564335777)) (node (lf 3277079) (lf 6493929531958414721038) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3318163) (lf 107762072190996) (lf 319495)) (node (lf 127005338443943) (lf 138547391594586) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 8412643133699505373228) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1022395190134030348) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 112159112134684) (lf 8117540254620284813338) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 1144009971319816220) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 1135006070465806388) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367650955440) (lf 10738229280) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797335) (lf 94564040146949) (lf 107764488110136) (lf 2214797335)) (node (lf 134702591025301) (lf 126450683035676) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 138546787336246) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024123) (lf 7969660049559096819724) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850933027127318) (lf 1026922978682372154) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 34638576148511) (lf 9298077834343338311710) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132901) (lf 8486466156383682871372) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 7010483402019495477262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3285391) (lf 6493974572352735019030) (lf 1253509)) (node (lf 7046832169) (lf 1144040758115811430) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 1135001672419590188) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 16845471756) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 125353386082332) (lf 8560145022098342395936) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 5637586972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 7896134304032744914996) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 1022425978204897318) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 8560181070686570725444) (lf 14563942553)) (node (lf 93696104730988573316399126) (lf 6862963501421172195358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 9298077849736501100602) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 6493974566855176880140) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 105014032031887) (lf 1026932871938015237) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650795946142) (lf 1134993975838195742) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 9298122896727891165262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8117423154432903200782) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3440975) (lf 7674539170375017906196) (lf 286731)) (node (lf 12013838499) (lf 1144027564110495822) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 6862999537914772619308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241449) (lf 1135033558256894036) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 3441021) (lf 114359276273686) (lf 11476787339)) (node (lf 11611234443) (lf 1080950779503951900) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849485) (lf 837765193840148526) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 1022431474555158548) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 837756401169678366) (lf 101166076067876) (lf 12013756563)) (node (lf 132503030833297) (lf 963882476215304220) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076869) (lf 9372080995515052818484) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 16845930564) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521691) (lf 1035926879268028468) (lf 51129505521691) (lf 51129505521691)) (node (lf 1024059) (lf 7527082316872943042590) (lf 1024059) (lf 1024059)) (node (lf 17114521759) (lf 9298122885732774887482) (lf 17114521759) (lf 17114521759)) (node (lf 3326221) (lf 108861046964236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3539287) (lf 6789140490831622602772) (lf 1597603)) (node (lf 99517413531813) (lf 1026938371710943318) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093574) (lf 9297996777246626889772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 1135032458745249882) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 94566925828124) (lf 8117360110635189665818) (lf 1171471)) (node (lf 130304007577741) (lf 810743593928343580) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1135002771931168814) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 1130524463084568602) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447000599) (lf 1144001175831429150) (lf 104465416306736) (lf 47832447000599)) (node (lf 12550824099) (lf 125351037141020) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 6040485942) (lf 16577667287) (lf 16577667287)) (node (lf 16577798329) (lf 16846225512) (lf 16577798329) (lf 16577798329))) (node (node (lf 6241361933) (lf 126452763508790) (lf 6241361933) (lf 6241361933)) (node (lf 11658900732827557789724) (lf 7896044219945569435678) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1876195) (lf 9372080998813587701818) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 7674521152677973508110) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1368199) (lf 3424613) (lf 114359142055956) (lf 1368199)) (node (lf 1035920284480454790) (lf 1035953267547095140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 963864884029325356) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1022405085738827788) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 113258757996572) (lf 7010501426313609642016) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 927840484519739420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 8412553066105004310580) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 1130507971080994852) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 1035922479140667397) (lf 107764890763326) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1035953265466703900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205720621080) (lf 1144039658134208566) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2072827) (lf 8117243009348296425484) (lf 2072827) (lf 2072827))) (node (node (lf 88521357615255) (lf 1135009369000722437) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705567) (lf 9298086841542593069086) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 1135019264605634636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 8117288046444081840142) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3457393) (lf 7969714098252183502870) (lf 1384593)) (node (lf 12416524455) (lf 1144046255673950320) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 9298185928430976794668) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484301) (lf 1022408384407977998) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 131950321729564) (lf 7969876233336327274528) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 126450682740764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 9371873829932193398836) (lf 16174948557) (lf 16174948557)) (node (lf 2056403) (lf 15235072038) (lf 2056403) (lf 2056403))) (node (node (lf 50029859676187) (lf 1026916381478387758) (lf 8117540277710028996676) (lf 50029859676187)) (node (lf 12416622761) (lf 8412490003615593103390) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605901) (lf 927843783860142138) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114718399) (lf 7305631306099873546252) (lf 17114718399) (lf 17114718399))) (node (node (lf 10671546511) (lf 1035940073407561804) (lf 10671546511) (lf 10671546511)) (node (lf 466993) (lf 9371972897029367824414) (lf 466993) (lf 466993)) (node (lf 62129454243941) (lf 9298185947122674466894) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 108861181181966) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 6051252713483388846100) (lf 1204357)) (node (lf 1351717) (lf 125353251864660) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 810742496966901804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 1144052852273938516) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 6125039693076896153626) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 810742494416699420) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 8855274920576303972398) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1022401787874983958) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 86870478979102) (lf 8117360117232259432486) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1135019264605519900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132995510293) (lf 102260621656118) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 15235334214) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378253) (lf 1135006070465789959) (lf 1946378253) (lf 1946378253)) (node (lf 8389091373) (lf 9297969747952281223198) (lf 8389091373) (lf 8389091373)) (node (lf 1810641) (lf 1080966172667232314) (lf 1810641) (lf 1810641)) (node (lf 3178773) (lf 120955675049996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3277145) (lf 8117360107336654782484) (lf 303109)) (node (lf 8412490009117514285188) (lf 125351037190149) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 7896125292435443646508) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1144052852273938522) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 98964972404764) (lf 7969849208440028119066) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 927837185984806940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 1080959575597465646) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 1022408385615937568) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 94566925910060) (lf 108863462883376) (lf 84023517546404981246148614)) (node (lf 3825639445) (lf 139646433132572) (lf 3825639445) (lf 3825639445)) (node (lf 14430134423) (lf 139646433132598) (lf 14430134423) (lf 14430134423)) (node (lf 16443449529) (lf 78074720927756) (lf 16443449529) (lf 16443449529))) (node (node (lf 34636831121435) (lf 131948911968263) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341791) (lf 8855274911780210950174) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8412643151291691417676) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 6493947546356924235790) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3408231) (lf 127553281785876) (lf 598033)) (node (lf 2751782949) (lf 1135032459349426276) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1144008871808499756) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1022421578413490188) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 9060384796) (lf 7010555469509138186272) (lf 2214731789)) (node (lf 105015240155303) (lf 1026919677798285340) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 7600977391653600460852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1022435873675477028) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1135001672419213317) (lf 8117504245614475083838) (lf 10268893333)) (node (lf 34638441930791) (lf 1080990361923141660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777817) (lf 1144046255204073526) (lf 1777817) (lf 1777817)) (node (lf 14020088513050675347548) (lf 6493947545257412608012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357582479) (lf 927853682350473292) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911243935) (lf 1035914782559600670) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 9372026965513663807564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 8117315068041846112270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646761) (lf 3391859) (lf 8117315072439892623382) (lf 1646761)) (node (lf 15637749925) (lf 774706000279355420) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9372026947921477763116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1022435872199081998) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 138546786828295) (lf 7969930276531855818784) (lf 1204243)) (node (lf 62125695688749) (lf 918836583665713180) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1135006070466052148) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 11811971120) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 1135002772535476270) (lf 8117504250012521594950) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 9371720695450234617886) (lf 4228341787) (lf 4228341787)) (node (lf 51132995575837) (lf 9298086856935755857978) (lf 51132995575837) (lf 51132995575837)) (node (lf 3547567) (lf 87970325725196) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 1441185969377509408) (lf 9298239963929923944478) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227497) (lf 117653784674388) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 120955809267726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 7010483405318030360596) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 131950321729620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 1144031961552732246) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 7231844337501482516506) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 927836086473162780) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 918829987132964910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1022431474689376278) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 1026907583170199557) (lf 8117423167627042734118) (lf 99516071190675)) (node (lf 3691421747) (lf 113255738097692) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1144016568389681206) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 15235416144) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830101) (lf 112159112134710) (lf 2214830101) (lf 2214830101)) (node (lf 1024053) (lf 86867458834462) (lf 1024053) (lf 1024053)) (node (lf 1712289) (lf 8855464078357723643962) (lf 1712289) (lf 1712289)) (node (lf 3326229) (lf 8117234003248553295886) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3440987) (lf 8117423157731438084116) (lf 1351813)) (node (lf 56628540153895) (lf 126452763508826) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 9371864818334892130348) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 9372081021903331885156) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 102258473926661) (lf 107762474844186) (lf 113811198697611)) (node (lf 1433647) (lf 1026916379263352860) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9372080992216517935150) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919587536) (lf 1022425977802244128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963857191877664902) (lf 918828890909671468) (lf 120958090969136) (lf 963857191877664902)) (node (lf 101716973740197) (lf 1080981565829988380) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 1135024762163740726) (lf 16577650839) (lf 16577650839)) (node (lf 135256306548920) (lf 6493920523659648335884) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 17044242358287) (lf 918836587491065914) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 918821191039942686) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 112156226519116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326241) (lf 7969687072256372719630) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1253511) (lf 3309929) (lf 7231817313704694988822) (lf 1253511)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1022435872064864268) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 6040027141) (lf 101165807632416) (lf 5436088337)) (node (lf 131403519221903) (lf 1144013269854748700) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 8855355988668131672116) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 1022413883576811558) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 810743599364210734) (lf 8560280146579838173246) (lf 10805780629)) (node (lf 34638307581975) (lf 1144046255204073500) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374874) (lf 7896125300132025040954) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105000063196) (lf 7969687071156861091852) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12819112095) (lf 112159246417996) (lf 12819112095) (lf 12819112095)) (node (lf 105015844126878) (lf 9298122870339612098590) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805324288167) (lf 1035941170838667342) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 96766553096206) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1812045835) (lf 3539315) (lf 96767089967126) (lf 1812045835)) (node (lf 1400875) (lf 837756396002066460) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 810743596478529582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1022401787740766228) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 139647037456412) (lf 8560280130087163756576) (lf 1812127763)) (node (lf 7583703085) (lf 102260621656092) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 9298122882434240004148) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 1022421581366280248) (lf 8389566549) (lf 8389566549))) (node (node (lf 86871821664394) (lf 837768495797583924) (lf 8560280150977884684358) (lf 86871821664394)) (node (lf 1126004372998078634) (lf 783713202218582046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16913244364) (lf 1035930175722389562) (lf 16913244364) (lf 16913244364)) (node (lf 3227913) (lf 8117360102938608271372) (lf 3227913) (lf 3227913))) (node (node (lf 10625473221738958618640) (lf 113258623828046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 7527055302971760164908) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1144031961552699476) (lf 15638257893) (lf 15638257893)) (node (lf 3162439) (lf 6789077440436839301140) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 6125012668180596998164) (lf 90119)) (node (lf 3422871587) (lf 1026933973798649934) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 9297942734051098345516) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257833) (lf 139646433181780) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476770955) (lf 3375485) (lf 8117459187627968741398) (lf 11476770955)) (node (lf 11745468587) (lf 86867458637852) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 1144009971319881774) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1022424877485293588) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 810734803405406238) (lf 8117360116132747804708) (lf 10403111059)) (node (lf 132503030849705) (lf 1144016568389681180) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 9298185932829023305780) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072821) (lf 15235268670) (lf 2072821) (lf 2072821))) (node (node (lf 18143888236565) (lf 98964972716084) (lf 127557308317776) (lf 18143888236565)) (node (lf 483381) (lf 9297942726354516951070) (lf 483381) (lf 483381)) (node (lf 1695903) (lf 8412679170193105797178) (lf 1695903) (lf 1695903)) (node (lf 3195149) (lf 8117450174931155845132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3424599) (lf 8117288049742616723476) (lf 1597579)) (node (lf 99517413499043) (lf 139647037456468) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 837764094328520748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 9298239994716249522262) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 138547525812229) (lf 87971265249306) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 1080958476085461020) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 9298086850338686091310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225344864161882050265136) (lf 1022421579353014298) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 98966248267908) (lf 1134993975837704197) (lf 101166881374256) (lf 98966248267908)) (node (lf 12550840499) (lf 1144027563506122780) (lf 12550840499) (lf 12550840499)) (node (lf 14564384979) (lf 1026933971449659446) (lf 14564384979) (lf 14564384979)) (node (lf 17114783975) (lf 15235514460) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329101) (lf 8926216246) (lf 1946329101) (lf 1946329101)) (node (lf 8389042221) (lf 7527109338470707314718) (lf 8389042221) (lf 8389042221)) (node (lf 120960776274080) (lf 9371981919621785370682) (lf 120960776274080) (lf 120960776274080)) (node (lf 3293463) (lf 7010438366023221690382) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3514795) (lf 8117459186528457113620) (lf 581639)) (node (lf 127005338427555) (lf 138547525812314) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 8855364991469339918380) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022398488668962828) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574581174406) (lf 112159246352412) (lf 120956614574106) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 98959670804508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 7527109350565335220276) (lf 13893165199) (lf 13893165199)) (node (lf 1085497268139327664) (lf 15235022880) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825410071) (lf 94566926204972) (lf 120958627840056) (lf 3825410071)) (node (lf 828761849185206420) (lf 131948912263196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603545) (lf 1035953265466703926) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040507) (lf 8117234002149041668108) (lf 1040507) (lf 1040507))) (node (node (lf 10551816850933027127310) (lf 1035930177802911802) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823216705591) (lf 927828390294700062) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 8855401037858544992332) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 7231844330904412749838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3375473) (lf 7010483406417541988374) (lf 1384581)) (node (lf 7046897705) (lf 1144040758250029158) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1144008871808548908) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 1022399588314824718) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 126450682527749) (lf 104464342564896) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 117653515976732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 927840485325258804) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023635) (lf 1022431475763118118) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 95666437783598) (lf 8117504248913009967172) (lf 14564139161)) (node (lf 1515577) (lf 7527046288075924013086) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 9371864826031473524794) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884832075838) (lf 6789122472035066576908) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10671579279) (lf 1026932874152804428) (lf 10671579279) (lf 10671579279)) (node (lf 516129) (lf 1144001175227154462) (lf 516129) (lf 516129)) (node (lf 9076843046387410583718) (lf 1080977167783510094) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 104463134605326) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3457359) (lf 7969687075554907602964) (lf 548875)) (node (lf 11476983971) (lf 117656670355540) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 7527082324569524437036) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145161) (lf 1144040757645852756) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 3473789) (lf 8560280124589605617686) (lf 13624270987)) (node (lf 11745452195) (lf 1134993975837704220) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 7896044228741662457902) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 1022438071625023508) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 918821194462494750) (lf 104464611000356) (lf 14161240211)) (node (lf 797232803100295312) (lf 112156226453532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327672078421) (lf 927843783054671926) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980549813) (lf 1022431477910601798) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944730714125) (lf 1080962875541815348) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959857181) (lf 810734799982854174) (lf 3959857181) (lf 3959857181)) (node (lf 17114456223) (lf 9371909862027747311674) (lf 17114456223) (lf 17114456223)) (node (lf 3162383) (lf 8117504218126684389388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1135024762163740677) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 9371783753541599313964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1080990361923141722) (lf 1941731) (lf 1941731))) (node (node (lf 43432789811215) (lf 94567060045852) (lf 96767358402586) (lf 43432789811215)) (node (lf 130303739076749) (lf 95661135872028) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551622) (lf 1144009971320127534) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 15234973722) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 783720902088310828) (lf 8117450194722365145136) (lf 47832447049751)) (node (lf 12550824083) (lf 126450682986524) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 125351037141046) (lf 14564384919) (lf 14564384919)) (node (lf 16577667257) (lf 5903597691702104670220) (lf 16577667257) (lf 16577667257))) (node (node (lf 1302559) (lf 126452897726518) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 837756398149779486) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 927853679062138956) (lf 1892579) (lf 1892579)) (node (lf 3473695) (lf 8117243010447808053262) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1630343) (lf 3457381) (lf 8117540251321749930004) (lf 1630343)) (node (lf 1035923583082487942) (lf 1035953267681312868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 94564040474668) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1022407284762116108) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 5637373957) (lf 8117306070738196004896) (lf 2214731791)) (node (lf 97318524510375) (lf 98961684070428) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 8855274923874838855732) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 1130511269615927332) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 1035922481221517356) (lf 8117459209618201296958) (lf 3825475609)) (node (lf 1098977826827436180) (lf 1080989262411497500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777879) (lf 1080990361923141686) (lf 1777879) (lf 1777879)) (node (lf 2089211) (lf 82472767504396) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615247) (lf 1135009369605242938) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638307647519) (lf 9371873817837565493278) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003056068993060733092) (lf 1144026463994593356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195187) (lf 87970459942926) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1646737) (lf 3482023) (lf 8117288050842128351254) (lf 1646737)) (node (lf 15637749927) (lf 1144052852273938437) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 9371972904725949218860) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 1022413881966198798) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879587985) (lf 131948911755271) (lf 8117450185926272122912) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 131948911968284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 98962086985780) (lf 14027432081) (lf 14027432081)) (node (lf 2056371) (lf 16845684774) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 1080959577006932014) (lf 118760409858116) (lf 50031738724379)) (node (lf 12416622745) (lf 8486276979910565527582) (lf 12416622745) (lf 12416622745)) (node (lf 51133398229021) (lf 8412643141396086767674) (lf 51133398229021) (lf 51133398229021)) (node (lf 1148555360443678910) (lf 7674566187574735667212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819095703) (lf 1035940073541779532) (lf 12819095703) (lf 12819095703)) (node (lf 466977) (lf 8855473070163815612446) (lf 466977) (lf 466977)) (node (lf 62129454243913) (lf 9298194954321929224270) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408193) (lf 114358739402766) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 6125039689778361270292) (lf 1335429)) (node (lf 55528357404707) (lf 126450682986501) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 8412526040109193527340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 1035945568885227606) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3408255) (lf 6493974574551758274586) (lf 1155085)) (node (lf 12550758539) (lf 94561624227868) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9297996778346138517550) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1022405086409916438) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 963857190736281630) (lf 8560081975002093977638) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 1144026463994478620) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400632900) (lf 1026922976333217846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 16845946950) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237069837) (lf 1135006071204577332) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389091357) (lf 9371756724247253647390) (lf 8389091357) (lf 8389091357)) (node (lf 1810593) (lf 1135009369000984634) (lf 1810593) (lf 1810593)) (node (lf 3195157) (lf 5534689832924518449166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3342681) (lf 96766955749396) (lf 565253)) (node (lf 8412526037914533249156) (lf 125353251864666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 918828888023990316) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 9298194966416557129828) (lf 1958115) (lf 1958115))) (node (node (lf 96217938927759) (lf 98965106622492) (lf 8117423161029972967450) (lf 96217938927759)) (node (lf 1062946280693907596) (lf 95663149137948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 1135002771931217966) (lf 14027448523) (lf 14027448523)) (node (lf 132507057856689) (lf 1022413883174158368) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 711652314142883974) (lf 837764097616855084) (lf 114361021104176) (lf 711652314142883974)) (node (lf 31339638464533) (lf 117653784674332) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1026938369496236086) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 5682263784414951669772) (lf 15638143161) (lf 15638143161))) (node (node (lf 18144022421519) (lf 138546787041285) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 9297996769550045495326) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 8855365009061525962828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 7010456380421731205134) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 5903651740395191353366) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 1135032459483644004) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 963864884297777196) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1130511268005314572) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 117653515763717) (lf 8117360113933724549152) (lf 3288473613)) (node (lf 97318524477583) (lf 1035926877187244060) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 7896125296833490157620) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 1044959919126413348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 114361960628286) (lf 10805780631)) (node (lf 34638441930775) (lf 1135033558256893980) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 1144052852273938486) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703836) (lf 6789095450437302304780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805829783) (lf 927853682484691020) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 1134993975838146590) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 9372081008709192351820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 91268994875406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 91269531746326) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 783713199668314140) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 9372080991117006307372) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 1022438071222370318) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 138547525812252) (lf 8117504229121800667168) (lf 1543675923)) (node (lf 3288719401) (lf 927843783054671900) (lf 3288719401) (lf 3288719401)) (node (lf 8855378520966094717072) (lf 1144013269855010868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 15235153968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776339) (lf 1144009971790233646) (lf 8560226107782356140102) (lf 102815008776339)) (node (lf 94905178124557991190806554) (lf 783713200205316126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556701) (lf 9371873833230728282170) (lf 68725718556701) (lf 68725718556701)) (node (lf 3383707) (lf 90169349013516) (lf 3383707) (lf 3383707))) (node (node (lf 2214846493) (lf 1135019265344110668) (lf 2214846493) (lf 2214846493)) (node (lf 1597507) (lf 9372080983420424912926) (lf 1597507) (lf 1597507)) (node (lf 13282160193960348811304) (lf 1035945568885194836) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227973) (lf 127552879132686) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 7231844334202947633172) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 138546787287045) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 918828887084285996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 8486529212276024311894) (lf 1007727) (lf 1007727))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 7305631313796454940698) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 94563637493788) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 9298077843139431333934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 1022435872735952918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810731505810817156) (lf 1026907585385365534) (lf 104464745218086) (lf 810731505810817156)) (node (lf 3959857203) (lf 1026933971449659420) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1026932871938015286) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 16846028880) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521685) (lf 112159246352438) (lf 51129505521685) (lf 51129505521685)) (node (lf 368669) (lf 1026907583170396190) (lf 368669) (lf 368669)) (node (lf 14832836817) (lf 9298185936127558189114) (lf 14832836817) (lf 14832836817)) (node (lf 3162391) (lf 81373390077966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3473755) (lf 104463537258516) (lf 1613957)) (node (lf 56628540203047) (lf 126452897726554) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 927836086876094508) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 9298240003512342544486) (lf 1859787) (lf 1859787))) (node (node (lf 113811198828687) (lf 102263507337244) (lf 8117459189826991996954) (lf 113811198828687)) (node (lf 34637904994343) (lf 1035923578652311580) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730831) (lf 98962086740020) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919587504) (lf 1022431475360464928) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963857191810515078) (lf 927836090164428844) (lf 127555160834096) (lf 963857191810515078)) (node (lf 101716973740181) (lf 1135024762163740700) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 125351037190198) (lf 135804116066455) (lf 135804116066455)) (node (lf 135255501242552) (lf 6789068428839538032652) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 34636696870935) (lf 102263507550266) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228243487) (lf 7896125284738862252062) (lf 4228243487) (lf 4228243487)) (node (lf 107598382910851810972958756) (lf 1080976068271833164) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178789) (lf 8117261024846317568014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3359083) (lf 7674539171474529533974) (lf 1384583)) (node (lf 3825541157) (lf 1135033558256893957) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 9371909854331165917228) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 1022438071088152588) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 8926216220) (lf 7231979448788838760480) (lf 5436219409)) (node (lf 105015105904783) (lf 102258474139676) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595533) (lf 9298077846437966217268) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1022418281623388198) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 95666437537838) (lf 120959030493246) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 1144052852273938460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191309338) (lf 918836584605384762) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089087) (lf 8117261023746805940236) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 963882479369502796) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044462) (lf 1026907583170691102) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 1080977167783460942) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 8117396132835138928654) (lf 3309881) (lf 3309881)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 8117396137233185439766) (lf 5033271307)) (node (lf 3154485291) (lf 918821190502694940) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 837765192095285294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 1022405086275698708) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 774706006386376734) (lf 120957017227296) (lf 10134659219)) (node (lf 7583703057) (lf 1026922976333217820) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 1035926877187555380) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 15235219512) (lf 8389566517) (lf 8389566517))) (node (node (lf 102265185853586) (lf 918833288956182580) (lf 120959567364166) (lf 102265185853586)) (node (lf 1126004372998078618) (lf 7895990176750040891422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1761487) (lf 1080966172667183162) (lf 1761487) (lf 1761487)) (node (lf 3260681) (lf 96766418878476) (lf 3260681) (lf 3260681))) (node (node (lf 10805829785) (lf 963883579015348302) (lf 10805829785) (lf 10805829785)) (node (lf 14161584323) (lf 783720898799976492) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 125351037190228) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 7969669061156398088212) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548871) (lf 3490125) (lf 6789095454835348815892) (lf 548871)) (node (lf 11208532131) (lf 1135020364117164037) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 9371729710346070769708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145189) (lf 1135032458745249876) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3391869) (lf 108861718052886) (lf 13624254603)) (node (lf 11611234467) (lf 1026907583170199580) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 7527109347266800336942) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 1130511268542185492) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 86870478733342) (lf 96768029491236) (lf 12013723795)) (node (lf 132503030849681) (lf 927853678659469340) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995624981) (lf 9371972909123995729972) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007269) (lf 16845881406) (lf 2007269) (lf 2007269))) (node (node (lf 18143888236557) (lf 1026919680013271092) (lf 120960775323736) (lf 18143888236557)) (node (lf 483373) (lf 9371729702649489375262) (lf 483373) (lf 483373)) (node (lf 2089119) (lf 8486466146488078221370) (lf 2089119) (lf 2089119)) (node (lf 3244301) (lf 107761535320076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3473751) (lf 8560009907512451268628) (lf 1335443)) (node (lf 125905692565667) (lf 117656670388310) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 837764094731173932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 9372081014206750490710) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 86870344319004) (lf 8117315074638915878938) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1135001672419213340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 963865983540953134) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1022431474957811738) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1134993976576671774) (lf 7231979457584931782704) (lf 1237015)) (node (lf 12148170915) (lf 117653516222492) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1080977167783411766) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 16846127196) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 9060433974) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389042205) (lf 7600896314765679738910) (lf 8389042205) (lf 8389042205)) (node (lf 827491) (lf 9298239979323086733370) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 7231799294908138962958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3375461) (lf 108861583835156) (lf 1171591)) (node (lf 783718705347707014) (lf 139647037456474) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 9298086849239174463532) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1022399588180606988) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574514024582) (lf 113254932381701) (lf 127553684439066) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 837768490630152220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714383) (lf 7896044232040197341236) (lf 16040714383) (lf 16040714383)) (node (lf 974965) (lf 16845635616) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 1026915279751708677) (lf 127555697705016) (lf 5972893719)) (node (lf 1098979476296319140) (lf 138546787336220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691760790363645214744) (lf 1080989262411497526) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 81373255860236) (lf 1007707) (lf 1007707))) (node (node (lf 10551816850933027094542) (lf 1035930177937129530) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 34638576082975) (lf 927828390697353246) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 9298122895628379537484) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 7674566188674247294990) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646725) (lf 3408241) (lf 7231844335302459260950) (lf 1646725)) (node (lf 11342766245) (lf 1135039055815114757) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 8486529189186280128556) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1022401787338113038) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 126452897726492) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 6040240156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 8855364995867386429492) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 1022435873809694758) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 963865986829303854) (lf 8560226106682844512324) (lf 1269787)) (node (lf 3825655861) (lf 774706002963824670) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605909) (lf 927843783457488954) (lf 68725718605909) (lf 68725718605909)) (node (lf 14093884496544902529086) (lf 7010483400919983849484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095707) (lf 1026932874287022156) (lf 12819095707) (lf 12819095707)) (node (lf 4228325425) (lf 8855464062964560855070) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 1135020364117262414) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 7305793436785970806798) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 8117261028144852451348) (lf 548883)) (node (lf 12013854883) (lf 9060434004) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 7600869300864496861228) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145129) (lf 1135039055815114836) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 3506557) (lf 120956346138646) (lf 11476885643)) (node (lf 12550791339) (lf 1144001175226662940) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 837765194242801710) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 15234924564) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 927828393717252126) (lf 8117450188125295378468) (lf 7748434236364146507923)) (node (lf 1080961229026328744) (lf 1026932871938015260) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51133264076821) (lf 102260219002934) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 1022435875957178438) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378261) (lf 1135006070465789957) (lf 1946378261) (lf 1946378261)) (node (lf 8389091381) (lf 810734800385507358) (lf 8389091381) (lf 8389091381)) (node (lf 139652339712158) (lf 1026922976333479994) (lf 139652339712158) (lf 139652339712158)) (node (lf 3244303) (lf 114358605185036) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3211609) (lf 90169885884436) (lf 106501)) (node (lf 125906229502117) (lf 1135024762768031830) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7600977387255553949740) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1135033558256894042) (lf 2056429) (lf 2056429))) (node (node (lf 43433863667727) (lf 95666437472284) (lf 8117396139432208695322) (lf 43433863667727)) (node (lf 792728653582860428) (lf 837765192095219740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920481182758551566) (lf 8855401021365870575662) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192074417) (lf 16845586458) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 783720902222528556) (lf 107763951239216) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 131948912214044) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 131948912214070) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443580633) (lf 7674485122781442850828) (lf 16443580633) (lf 16443580633))) (node (node (lf 18144022454295) (lf 131948911968261) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341815) (lf 8412553054010376405022) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 7896134317226884448332) (lf 1859779) (lf 1859779)) (node (lf 3490079) (lf 82472901722126) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204817) (lf 3506533) (lf 118757188632596) (lf 204817)) (node (lf 1035923583015338118) (lf 1080989263820882020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 1026915279752036396) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1022408384273760268) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 8926167068) (lf 90170691190816) (lf 3288473615)) (node (lf 105015240155307) (lf 963869282075574300) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434569) (lf 9297996781644673400884) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 1130512369127571492) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1080958477495304236) (lf 8560181067388035842110) (lf 5972959257)) (node (lf 1098979476296204436) (lf 1135032458745249820) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384921) (lf 1135033558256894006) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 5903651734897633214476) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282395) (lf 1135009369739460666) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 963857187447930910) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 9298185946023162839116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 6494001589552452780046) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384601) (lf 3506545) (lf 87970996813846) (lf 1384601)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 9371981911925203976236) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 1022421578547707918) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 131950455947292) (lf 8117459193125526880288) (lf 14027071633)) (node (lf 1450033) (lf 138546787041308) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1026919677798547508) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 1022421580829409328) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 1080959577141149742) (lf 8560280149878373056580) (lf 50031738740763)) (node (lf 101716906541208) (lf 8855211861385427648542) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718605853) (lf 8486430117691059191866) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 7969714092754625363980) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 1080976069681348684) (lf 12819095695) (lf 12819095695)) (node (lf 401441) (lf 9298194927933650157598) (lf 401441) (lf 401441)) (node (lf 62129454243881) (lf 9298239990318203011150) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 8117540248023215046670) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 6493974571253223391252) (lf 1597573)) (node (lf 55528894308389) (lf 126452763508820) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 8855247897879028072492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 1080981565830021206) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 3441023) (lf 6789122479731647971354) (lf 42334217805837)) (node (lf 1417261) (lf 837764092583575580) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9371783754641110941742) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1022408384944848918) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980732527781374738436) (lf 86870344810526) (lf 96768163708966) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 113255335444508) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974708232082422267924) (lf 1035930175722176566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 1022435876628267088) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241361947) (lf 1144013270325116980) (lf 6241361947) (lf 6241361947)) (node (lf 434221) (lf 837756396002263070) (lf 434221) (lf 434221)) (node (lf 1777873) (lf 1144016568389943354) (lf 1777873) (lf 1777873)) (node (lf 3227925) (lf 5682263785514463297550) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3359067) (lf 7231952420594004721684) (lf 1155205)) (node (lf 8412526040113757855876) (lf 125353386082394) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 8412634126500250615852) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 9371981942711529554020) (lf 2056431) (lf 2056431))) (node (node (lf 113811198713999) (lf 8925921308) (lf 104463939911706) (lf 113811198713999)) (node (lf 1062944631225090188) (lf 963865983540641820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 9371972905825460846638) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 1022418281220735008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7895918115861830975622) (lf 837764097751072812) (lf 118759067680816) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 1026938369496236060) (lf 3557072917) (lf 3557072917)) (node (lf 16577650887) (lf 1035945568885194806) (lf 16577650887) (lf 16577650887)) (node (lf 135256306680024) (lf 5903624713299868942348) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 34636831121431) (lf 138547391594550) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228309039) (lf 9371783745845017919518) (lf 4228309039) (lf 4228309039)) (node (lf 64328745918533) (lf 9298086866831360507980) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244321) (lf 7231817309306648477710) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1106053) (lf 3457383) (lf 6493947550754970746902) (lf 1106053)) (node (lf 3825541159) (lf 1144039658134208517) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 8412679162496524402732) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1022425976460066828) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 117656670355484) (lf 96767761055776) (lf 5435957261)) (node (lf 105015240155279) (lf 1080962874132037660) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 918833286070501428) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 15235055652) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1135001673158066220) (lf 8117540274411494113342) (lf 12416393367)) (node (lf 31339772698647) (lf 1144040757645852700) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 7600977394952135344186) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105000128748) (lf 7305604284502109274124) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 105014166282383) (lf 112155823800325) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 963857187716382750) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 963883575726997582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 7010555459613533536270) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3473779) (lf 7010555464011580047382) (lf 1138699)) (node (lf 15637815465) (lf 810734797835190300) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 6862999539014284247086) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523751535) (lf 16845488142) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 139646432673797) (lf 114359947362336) (lf 1812111379)) (node (lf 3288719377) (lf 102260219002908) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 963869282344288308) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 11812167728) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776331) (lf 1144009971924451374) (lf 114362497499206) (lf 102815008776331)) (node (lf 105015911276699) (lf 6862972508620426952734) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718491165) (lf 963872580610719802) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 8117315066942334484492) (lf 3178761) (lf 3178761))) (node (node (lf 2214846489) (lf 1144026464464650316) (lf 2214846489) (lf 2214846489)) (node (lf 4765294659) (lf 6641611587432091074604) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960214593576) (lf 1080981565829988436) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260741) (lf 5682272796012252938260) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 7305631310497920057364) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 138547391594580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1026915279751790636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 8855464093750886432854) (lf 909387) (lf 909387))) (node (node (lf 112711552868493) (lf 9059926021) (lf 7674566195271317061658) (lf 112711552868493)) (node (lf 3288702989) (lf 963864884028997660) (lf 3288702989) (lf 3288702989)) (node (lf 8707800064226900869260) (lf 927837186387722286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 15234940950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 1026907585519583262) (lf 107763280150566) (lf 83572884127876)) (node (lf 3959873587) (lf 1035941170838618140) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 1080976068271767606) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089207) (lf 1022438076188426328) (lf 2089207) (lf 2089207))) (node (node (lf 2214830093) (lf 113258757996598) (lf 2214830093) (lf 2214830093)) (node (lf 1024045) (lf 1080950779504148510) (lf 1024045) (lf 1024045)) (node (lf 14832836769) (lf 9371972912422530613306) (lf 14832836769) (lf 14832836769)) (node (lf 3211543) (lf 5682272792713718054926) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3490139) (lf 7305793440084505690132) (lf 122887)) (node (lf 88858040197222780681601030) (lf 131950321729626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 7896134299634698403884) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 9372081023002843512934) (lf 1859755) (lf 1859755))) (node (node (lf 6420178585566483398790) (lf 102263641554972) (lf 8117504225823265783834) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1080959575597105180) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 1026919677798301748) (lf 14027448463) (lf 14027448463)) (node (lf 8892402629997261095088) (lf 1022435873407041568) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 94563637493765) (lf 104465953177656) (lf 1253401)) (node (lf 101716973625493) (lf 1144031961552699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 126450683035702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134155989614776) (lf 7305577262904345001996) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 34636696870927) (lf 102263507599418) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 918821191442595870) (lf 8523341871) (lf 8523341871)) (node (lf 107598678058756990325784612) (lf 1135019264605585484) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195173) (lf 84671925010446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3391851) (lf 8117261029244364079126) (lf 1646727)) (node (lf 7046766629) (lf 1135033558861054054) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1026915279752085548) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 1044959917515800588) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 9060433948) (lf 7969849211738563002400) (lf 9731956877)) (node (lf 105015105872015) (lf 112155286749212) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 9371864822732938641460) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 1022421580158320678) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 95666571755566) (lf 7674737355146901635140) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 8486421110491804434490) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141422) (lf 84671790792716) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 105014032031895) (lf 112159112249420) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650796044446) (lf 1035914782559649822) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805189808295) (lf 1135020364117213262) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 101164599672846) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812062219) (lf 3449251) (lf 101165136543766) (lf 1812062219)) (node (lf 3959791659) (lf 927828389891653660) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 95663551856686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 1022408384810631188) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 783713199668314117) (lf 127554087092256) (lf 10403094675)) (node (lf 97318524526761) (lf 1035930175722176540) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1080962874132348980) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 16845832248) (lf 7852564565) (lf 7852564565))) (node (node (lf 102265185853578) (lf 927840488210939956) (lf 127556637229126) (lf 102265185853578)) (node (lf 1126004372998013082) (lf 783713202621235230) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2089175) (lf 1135009369000935482) (lf 2089175) (lf 2089175)) (node (lf 3293449) (lf 8117423153333391573004) (lf 3293449) (lf 3293449))) (node (node (lf 10805829777) (lf 113258623877198) (lf 10805829777) (lf 10805829777)) (node (lf 13624729795) (lf 7895990184446622285868) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 126450683035732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 8117243013746342936596) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p29604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c92285d4938f1c6428f92170ba9270e4418784932b058c4bdc0ed00e9255e49b92bb0dd21b8431b86d90d7a1aec39c92a704ea03c44bd899500ea475c02685e312ae29824bdc97b132b00ec01e8f2b1db216d4785497b81e21b64370873904ea4a9c03a91d70c6e1ba437085e3009a1d3c4ab838b138d255e7958eed0ba63c5249bd2bb0dd21b8431b86d91996270c30386bd0d76172439c85cb04ea03c401e807512ae1d3c1cf839b071624dc117897a92af1d3c4e78387070a255c117899493874aec31b8a05138609d430786bca5771b8431b86d90c1a1aec955c4530e6d270e66586430c6e1d3c95586c1138636745298a5500ea03ac15a92ba93871d3c77c838b07de270c4e08ec7257b03bc03a52ab99961d3c95e839f071630a44e189c125554af6665874f1b3a294c52a807506164aee1c38c6a940b332c37086d90e72183c3068eff07da0fac7638ef90d722812665c6e10e9e1b649538ccb0e763bfc0b183ed1d8d332e303836d199636741c28d0499970db4303839b0716332a953c6e10db21cdc0b28738940b190431b86c11e3a4a9c076807523a2011c78a84c91cee12ac50252b980aa08743dfc7bf0ef14ade21a92a8a56b015426c92ada55a1dea959c43f029e152c958c4d9255f20c4956c87d10254aae1858074a55301543be88631066152a953cf1d0c8200f401b849f1e16398c23989e4a54b0cbc1b752a3808e0bb2950ca5914b601d294fc5651c0d05fe0b2807482fb05fc010817ca53b0c0c34782e8a537465437d86170ea5496e3a6869724b51f9e3a3831f02de46942ad87e70fe2210294cc74d0e4a1a443b643638e3a0d8a94bc87f10494a56422880ea527059413a80f100e94a463f887e6a51f1f5c946c86d10ad4a2e17882c6a513107478952298ca248a290cc5a924314a1e389867d0ebd0d8e0968362a50b10742ea52439122490a941c5eb0d454a0604b840508fd49fe26e84c8a4fb118c24d527b88a201d23d4c8810f5147e68fc80548fbb210c3ee527989fa148293bc6610d751dd633b8774a4eb19dc3af52738d1e1b02938c8610c5149be34782e4a4db07d409680af038d221e3a187150ec51dbe3b78886a4d71334353522f8e8e117c32c922e906f0a3c32347758e8e224492188370ebe1dd436388850ea549a64498836a4871d1c2ae855b0c3e490a3b2c7450ec9499e3418764a4cb1c5c3b148918e86224444a87750ede221441c855d0ab6185c36487528627041409e430f862601ac18747618d0a1d1438b83cf0ec1498e3468646a4c31d143a991ff24bf1d14389867d0ec149762d485d8a467118c919525b87aa1db292cc26d04ce172a8c7c5ad0b62092242ec77510ba18a241fc83f231e46ca3b8c771107d495e2b79252a4ab19642b592538e8a494c3a988850eea20dc44887eea4a7118434187450d8e1b243af91ad0ab149464448838a49f119c232802ca49b1d7c8d6d1ad1071492e014817aa49319b4158524785f61a8a922d21d112d490e366875ea48316bc2d8802ca47f1c543af523d911a20164368804a47715e4335875a88fb1944266845d012e11f291cc6a3246f221c4448866a46b464443252338cde477a918c4fb0aca1562917c8950ede20e44488775110a15ac3a986c90ab148b633b922b8e8a1d82914c2fb0d4d489e2d5870b0cca172a912c0bd051e0f4c17452238b5619a48ef51ffa3fe2242908c74504fa4842910c3eb06b9487e2eb87c9243b21fc42a521b85020b1290cc41d0bb1485e42b886d104d485615b921381d20c52908c3bf05e2483e3b391fd05894836314883d10da2182905c4f90a3d1d7e3a2875ea413156423e9205a40a20da903c891240b224c400520385020be41625201906e47fe44988848f9721b43e551fd8f9621b444c51fb848e1a5412551f990c61df28fbc3f9084d0d3e01d8267040e08d21a2c3450dbe0d3a8fac04b04d20b4c12351f38f2a47c644187b48207040c08086f4a3df0c941bd51ed80721c24092452b8b361b02292c5250a561bd28f5c03902ba01d28f4c2070465479e3848348a3cb01341ff84630849478e13482670561478626183ff084946368c691e1085610a425c83f909354786222844709354636261918ca3bf1d3c1448646a3bb1a4c8edc4630c8d476616983daa3af012c1358074823b03fc08e51d581fe057408e45318a6e14c437a51d382c208028e8c04d089601d28e7d0ff0d3e43da8e6c74f07bd472e2d6874d0e4a1bd28e4c36f238f1c241a651c581fe0cfc08e51c38142028c8e0c66f056146fe0738200814300dc05047bf91061efa8dec2670096081c12547fb91021fea8ddc4e700e90f1e1e391b9815e07128dbc0e9014546d63a586650e161d5a8d9c7450e2e0f443b351b188aa01d23f1c87510fe1f8a8d7c0fd02451f7e44987dea33f1d1418f871706ea467c3b051ad8ede22528cec5a70e02195c8ce51ab864a0d328d4c5ab0b911fbe3a2868308c21d7c36685588ee71dcc3f751a7889e1cda8d2c16f06e9468e09681c2a3431034016519f912a1f8644487e0a33b08642e0519b8e8a20dc41c87750ede221444a87530c261d7a8ccc78d1102204242fc7450d0a09f43b08629112a222442f51978656092a8cac74709f6159c2ac519387f211143838414a323224c448518f8ee2226a8c6c3ff0859462e034806f062d) (ReplayFast.packedGroup 6 0x39dc01e862900ae00540328247104a1d041dd83bf12b91d0602b8065002a091c3a08ea112b51d063a08ea113151d06342871324be226443688571d42261c4bc823d0e813a8601c803b1d2139de7508e770db13a860328061006e004400b803d1d9a3a84345852b0b2a166c2c1830d094a11ac8ef4ecd9d421c7c407803900763b34748895a9d9b015c0328015048e209401c803b1d9a3a444c5823d21a20f5c48181f511653b3601c803b1d2225e2750c0390076265c748c70923553a1e1cd829c9cef1c7c4078e638b0e0f6a72ad0931ec2063480a48258bfa1c844124a61a0523dcc0c690a4945f1a3427086c0941317f434486bc93e713f42ad480d90da20324d3c3bf076a258249ec039006e00f480e8f69031a426a42ac51125a520c61cb89548f934a3c4cf429d853a1bb44aa83971322215441887c890ab1c241cb89908f931bb43e48954906300e401d91aa8f930e1c4e646ed806e00ec181828505650a7614e85fd14be25cc34085e9007a18a452985a704b620c44db871b047a175c42a887f0f92269c49e895505e21bb24d3c97300c200dc01d806505de0c34162827b056d267e18d836706b9259e31d86c08fc71f8c36a49578d021c6c11e921f059120c61df88310e3e29ba49ec03700760ae214ec29d00763b5c14e803d0c52294c78485b51e5124de1298ee890c30154965809c90630eb41df8a6f101f1a2c3b6429d936e0a7401e8629101e294a412c6890bc5203e384899100c600ec01e806506ce0dbc8a3910b0b6a450a14ec29d14de1c7c34587370b2e1aea14ec29d14121d9e34684e10d751d062d3803b007a44042eb85b5223d1bb613e82c48bb31c8c2a68736853b1a0c3a2803d0c52294c2d3829d0d121a3c52f89730e260efc3b38899112e21b443f8857104a176439b854d0dda21822ecc831136e08f42ec429d8d061d1435d84cb09d627cc22e8741095a202c407887f108a209444d88610e6e1c4414e876690c315042a68a2f143e1c549054741883620c439b85e10a9a1d02418c7210e461d0652f86ed883a28ba314c5ab0c51190642a887f101518a638386070b910a761dd89b684b7190c49b895704b600ec01b829d0c821ae415984eb0c51190601b803d0c82127c41889f2853b096c01b803d12ae17f449b874d0c821d3c32986f9053a127c36c883113d626ec4ef89d9076a159c93046d98716274214ec9370ca6096c01b803b007a255c32186410d720acc31484dd0946158c376829d0db11bb601b803b0e9a0a744ac46d9927a494c4a246298bfa169c3a687410e9e259c32a86d9148629bc4e68a5f12aa117c13f867d0c522184436883d2462287a36cc74f0db21bb2426c86d10990a7677c8ed9053a398a4b3c9bb13e60e4c49d46ed937a0e4c4a046d9807200dc01d803d0dda1b642028e551d0e3b341508337069a24c2418cf1d1e1611cc73148118e9a1d3c16b83e08f7719f42ea477b90fa1dec02a4637902e07ec3f587ba89af4ab402a43e98836132212dc9670db21b8495d89570c1e18dc12d86c1126e0fa44d685fd0d363b1c26b873507da3bfa3dfc0550f7e086a3c6c84b10fe222a26bcf1d0db21b844d68ec701b61cec791843f029e135c409881110fa2204418878d0a96152428d899f085200a41fc8f0b0a223a440ae811e933f146c3a686410c6e3c54022851d1d42055c03a80e901c6398c73b84c900f2163c0d680b292cf1b6437092bb12ae183c31b825b0d8224dc1f489ad0bfa1a6c2538f1d1d8e036c530873b1e4610fc0a78eed0856259c78a80e3008a01d48f581571d223a844cf89a69ddb3c74791843f094e1bac370851b0a9220c443e881309b23bb44b3853f01c646de0ab80749ddb11b421391f7004a3c2c23991b71cc52986530854f00ea038c294896694c3129c215896701c625ea502c2d3049127f66658548935b26543be873a934f03d428e85490262268e416879d91021e724cfc74d035a163a4bdc55300e9257e946883c8efb05844bd43e98c6e17f42f485a70c82011c02684c907d21cd43be896712bd21ce44488730da9259e78e8f15095639da4afc6eb00920134370853f13fa3c8c28e8f148efb012475043e98c82011c31b804d099201243a686e10db21cec1f48ea10efa0d5c77f477d80963bb21f4c5411372269c4d6899f0cfa15344d184fd083a271a12dc93712ae4aec27986e10db2257c39d86b90bfa183c2d98ef91e46259c03a91eb027e0db40b081571d223b1c750803101b201041f48a0504960d3c0158ed9082a096c785843b0a2201543be886310664b323d0c1fb14c21e821f4c74d0e9e0f741f48f0692cf3c8c77c86eb0dc2190c31b8049008e012c0268ea11cee3bb41738f150a7e0afc28e8966a5a74b3408b92d1905e1e564418794a59f306c1c78c2ca59b10ec2a552cb93861de24afc6b90e6a257c0778eff25963be24afc7350d72183c77f8ef912be01d40b192cb87e23b1a4afc637008e190c02582e700923bfc77c8ea11cee3bb41ab82bf12bd4b2607a8130a39b1d348e651f182b204d23c2d1f10f094b1e2a992c589e601d2961c35f112e1f5643f87d498330e641ce8c18a5831c0443ac87f10ea1b5295fc87d10614a9e01f807f03f602c43d98f2b91021e32665c83114c321f43db4a058e9a190c31b874f05ce0b940f783de939f1c4c33e853f0836)) (q (ReplayFast.packedGroup 6 0x1c2c8d45305a5fe34ba918cd510e0a48c427e856110da117c2b18d1f260719ac3aa53018112030297fd2c90ad22bb297ec5e90a821cf297dc5b90a2a4be640f884ea5ef19643a952f58cb215ac97592f3a4021d4a978c0e501894bbe406883ca5db19ac3ab52eb89fa15ac974c45f0ab14b9e7e681b71f5d4b7e1378236a59709dc30852c989f64b1e2308558a567145440d883aa55b10142dc529b85020dd2942c80b252e147a938c0e3018949b62b3901ca4cb09f442d523182d62bb2908c3f90851214622f8850939f1d144e7520f83ce05ea430c02f10c148261dc926ca38b1d1490751c38e8e48228d2c04725bd467e18092aca17316ac85c49c78b52271a8c6c4f1258d1f9e1e187e6a03b1d0c94d4a05806e470a2e4c5ab0b91255e2d4895693e7036c95948938e324a12444c6852421220e026918c91031d248d2487f878a467a43ec5a9259521ee0ce901c90f3010496447bb8b521eea43bc04b14091df613a877c90db1d144f9454f8e46153a435c15706dd218e3a2926490a31d1c9184125806e0492424c15d238916e62d385b8822b00c408a45d58b521752110c03304410876019821c843f00cc10f421b8066086a204c0350811101e01a8406813300bc04c409b805e026a04ec02f013904ce020813282630104098412f808204ba08cc031023102c601f80b0816700fc05942418086090211fc043047d102e01a840a844700cc11141178062045a210c0450841107e022841e8ec71d143b145d78b52175a422c88910911e0644987809043224c4284815912620823fbc8630fed1f0643187c08f13218c3c4479190c61e423fec86310291fd643187fc8fe321f43fa479790fa1e5a3ecc7f10fb11ec63f887b090532114414481f908a207a403c845100d1ebe42287ae90b721b4938484b90da21aa40dc87f10351fe643f884a8fd71fac3fc48358fd620d240bc7eb102d1ffe3f587fe9087210c42d47c590861f12191c88306451fce44187f28f8722043e146d590f61b52438c8790da91f3643b86d48f0321c436a43238f9a0c8a02ac78100a91dfe3bf80548ef31de402a47778eee015241cc895111220e42b052678e8a499a1bac74906e91d4e3a187528abb1d1c2ae45618e8e15822acc7470ab1156e3a3855a8abf1d1c2af45bb8b4e16ea2dfc5a70b7d16f62d385bc8b83169c2e0528f809a4a3a259c04d0965451e023914689cb198c27251f1809247c214ec74d0539203e3a6880e9dff198477f48578cc2215a12dc74b04b54a76142929ca3f7012c8fd52598b5649628fbc04d23ed49261449248a44b1a64912431380920c4a91dc74b24754b96341923ea3df1d3c8f751e1809a47828f4c26723d1475601c91d4823b00e408e42478096091a124c04b0491092e025824a849f012c1274429809a10a2216c04d0859109e0268426884b0134212442b809a10aa3b6c74d0ed90936025824c846700ec11951978096465a1c1c74f07051d663a58758814f00dc05340a3806e028a108c5b10421048e01c8122823f00e408f40c3808e030a063c047018d179e2d685e6a35f00e48d74137809204da09cc049027104f6024813c8277012409d40c5808e031205fc047017d030602380c0814b00dc05240a9806e02a2090c039024104d60248134a5c700e409245cb8b56172a2e6c5ab0b9917962d685e48bc716b42f145e18b5a1782118c03b046108de01d8236846b00ec11a4413807a104a208c03d0821105e01e8416882b00f420a4419807a10621bdc74f06f50df63a7837c86ff1d3c1bf43818e9e0e022e7c5ab0b9d1d6e3a5875a8eaf1d2c3ab47558e961d5295dc0472575447e3a1911ea19b1d0c86646298cba18a2376c6630dd9463e025918ea32700f48c952e1853e0a6c7ba4caf995e04b45c152df817e022c96ec08d0c8d4b6e85490d103623f5296ccff50362431a638cc7105f20bec6024c7199720bc463852d7885216bc20086f4a5ab3d247fc818d20a94b4e31f829505261bd427fc4ff0a0200b242ac14b006a2152965c67d0bad4aee07284b7228d4ab614280e501d60b9c8de82b2896712cc947c3ff084d487e36d86e30e6d451e04680c0a287011c02582e6a23f1d1c3a48d94a21716ac2e5873904e23e12880c7070c0e1cda866c7470e8a38ca85cc5b10c7e08d41594e358b4e16a471a44e586161392849cfe5057e44722e4c707234e172239fd0ed0b6a433239ec73d0dae1cfa833c5a512f715444bd4f159e2a2c4c6df85691b9540760c281991eb940560ac81570e75153e2a7853e9f8b1b9c36f8f858e6e1ce40b2836e9ed307442d24f619f8a419c0dd909a9e47428c83681bb1f953c7600c801b02f53c5678a85730ada380a78acb310aca2d1a785d041217206347c24eff8d1a137436044e58d1a13943604ee98b521a0438d8ee89ddb22dc2ba89a09dd308f42eb4825937615c44de47418b5a209214ec71f101d015e02b86ed053a1d047434ecd87760ed44cc4e87873e0e2c49a47419d0e015c14e828f0e8139de38f925a934f0eec4994857806e00f427584a480af0a7412d805710ae1b8c73b880f0db2269c7824e779cc60f724e2c4612329215e02b863f053a3a1c3a0c03700760e7c75082b71261015e14e825b1d0e39dc3a0875d00ae005403289a7048e0f74412911d10ae0e2c4b048578716271411e89988e83) (ReplayFast.packedGroup 6 0x71e6668563035a15fc2c18e251bde13f42308559107a20ec42087cb0faa4a5c3d880ad077204b438e85230836107471e87250d22179c92d823919720d840578687038e0fc41644ccd8ac637849b78771199a4d641c58da8a6b30f049d54ccd9bc24dbc41d92970faa16440d6857f0b0602b41dc838b1b1235c427e812d0e3a148c20d841d1b421c9434885e704720d8c1b08ccd06ca4d626f0cde10ac64ecc0b58b5b165e0f0480e93ab112a1dc43b2861f23294ece9d987710ab6490c27d8e10a7674ed41e093b2a76b4eac9d9c3a116b537860d68de0a763041409b53af86ce0c6c1af53ad877a09f49b353ab9136223c3b287630c261b1c3a953a982fa42929d1c70d1a5f19b43ab46738a8234ba1f4c71523660f4409686730392148c05583e89b374df40564d7d90821dc4948889b274535866be8b011ac2366c27d845f0dfe19542028519034a11fa9d3ce21274e15f49b051c58d0a47126e9c83b103620f44268e111c72374c5ad84fb0dfe195420285190b82044408982131a121c348d553a78ab615640b5845f16214e9610c87010b754e5e1e88862a6f7189c1ba536fa6f615f49b0936ea6f7158c9cb4e219c424dec0b584fb165d4e8e1e587650ec618843678374a7431a143b2539f8e1a1d5a9cec7050e754e6e14282b4a7330a1432353979c4205bc6be92c91ae14e5627d855aa7134e242ae5393880a17029c8c22f06994e3e19292d323dd4e3620d853ea6cb118434384b0a6b31c2439d4e218ab6157427d84611bb93786056857f0b060ee42b180ad26c24dec41d8841252e1ec473b8caf02d62cbc55f8b211c421bec23080af0e4a1a449b24caf9bc22afc65781f5038537866f0812d0386072405781f51641378659d8de103ea4d629c5c3d1025a21b49c4d35703851b563ec86d4a6231c3c98851ff8ea647fc3b15387a5a60e022f2c7070bc94e163118558a6df158c9b7855a92af02bc4ab53838e42179a9bfc56326fe21b29c0cdef26fa118444a92510aba4dfe0b58b58a6fb1a0c8d94ccd863e3332710ce2116762c849bc8b52a6f715642ad846102d62c829bcc12d083a148a710c71b0e3a38829bbc153026920fe19283808fcf05bc3f3855b0c4220fa9bac22f0b954dce2d4871b10e94dc6192837ca6df05bc0b58b00a6db22443b152658d0e49929b5c5e90bc54da6230845f1b694d661e69358a6cf02bc34382c6a6cb1a1c41e87710f96203444784b10ea6106c30c85e704720b2a666c31b19994d8e32282b4a6c313f427d8df6a6bf04b438e9278a6bb11840578687095d4d6e0ac813aa6b31184057855d038a4d5e3d88840a6ab09ac1265353864a0d229a8c15502694d3e117934d8cd2173a9a5c66708294d2634c8646a68f0a241bd5345864a1bd226bc28f07c5135626b84d4a6871dc444d8762a68322543b78752a67f194c37c8752a67b022c063533b851247ba992c0850141466e27d93209aa7058403a4d418ada15722f2c7210bc934e61e09266973f0ff420847c5a336156430b861f0ea647fc3af40ad973e02b42c18d531a8215f469c87150f8a4c9299cc77111364c9299ac70310e94c8637d8567203a466c2ac889526414c961e08762a643187c3af530b907a21342dc52598e6e17842a0841b0a3d34be2f487368bcb17ec2f085e50c561a5492c8d2f048d4bfe34a85e0a5e7207c4474d2f840e172a693c3f90849347e402881c8c071c9430184010e6d02b66938d41015a1bdc23087050e0e34bc6a892f31a8d100634887250892115c2f040ad815a4c842c787251a8234e427e8d27239610046a38d2f08c21bfc68f8d5125e7194c8ca856725e5472e2a886030e6d347e37f92ff107a21348e587370bd24c943aa8579255a347a8e5c6ff0a8216443aa866b264a347c2f4930a88031a4439285fb0e7217842f1826b084a10041fc91cb0b9a0cec7e253218afe354c6a08d2726421c143838d2f1aa2351c2b3865324a54c862a68d270afe354c05687271a821cdc2f485fb1a8e4c8499a8d50a643194c9909252a66f06bc84153359a5e4bfc41e884d264a1d5a999d0f721e212ac7e6533184da091a997c88f0ea54c9637f9324a65b49442ac532b880e1fac02a53298cca1c2c3aa53278892112c39b53258c9219ac2dc84051a3d4c8e10288928b9318242e453218ade2bb2207c667081e46a298fc74507960c74915887311294c1e14782eca60b199498352b3880a4aca918c089017d353608289b382ae04d2056cd4d173e26cc69c80ad1aa64a1c6a087c5912a49446a98d39173e1f1491840ad8b0635040568d26936735342be857f1a4e354c6a09287112a494498249af84f2184242cc28907011f161d08aec8a8b09d41b740ad8cfe16a438c841d040a224c2f484fd0e3e02b46a887050e6e150428f8d2f1046494497f40ad935e26cc0568d2e840b118427e885310b2494494a88290ac212c40dd8522815b107433f846109fa1d1c38c85a90df6465441e883b101a4a3494b8875096212b4449925d0a3e02bc056844104b208142a2877f0f8a08fa98ec2e905d60a34125531b8a3e4a5c41d531984b21dea98bc15d02414c56147837aa627022406352ad8caa4ab2985d30b256715949598850a62308bc1a3530f912a4944428530d880a45c280ed2510ede4072985c403080a351c33291a8a61304cc3ce8776a60f))) (q (q (ReplayFast.packedGroup 6 0x1c749918abc9563516c14d8ac124da2afca178ab925ea2ac42758abb0b062acc33f8abd8bfa2af255dd42f15724bd455886610c2617a40d6851b1586163c38a83c10cfa47fc2318763157a158c24d88990bf2100c42685b91575516e14d8ac124da2afca17945b15662ae497a8ab128c319843b3545b85362b040d6851b24da2afca1784a71572163c97a868b1562516633084eb0d75224e2d48892a4db49b455c5419a402157a936d26d1586516ca0c888524d20a6c560846128b1506614d8ac10c9a50bca0c545f8ea64804963545d9096491a991c5a90b06161c5598a75083a4c8aa2dc583156551668ca8ab495572aac14d839b15814cbe3b8864d265d087612f821ca8af055c09d545590961a82a29c06902692a461cf8a90a8331d4c2b38ab4a4db19dc93694190ebd49b655a829b15822254928876f24da2ae2a28c5e90d4147762d691dca89f05bc862544d8e120c941a3544b877648aaa24c5eb0cea491aa23c26f0619511614483e306f5510e560829b8e0a0a6aa20c0f1061950fe39385e0a48f1944923530b88f6132c35d46498bf21a2435d429b8eae4bb455887591572117c55a84fb0ac650bc32486650cbe2aec55f840505361c8455e85eb26161562a1ec84d10790a6e55a92ed1562199455d84050cbe19b454887590c922ae422f8563285e469c187912f05360a7c2e0943908fd50ee2dc847b2873201c42751a7883211448d3543784e608daa1ac451083150bea178abb0dfe2ad2a19c451082550bea1791b5158150c632e86070b960cfc39e542f8df62ad2365c6cb0d8e1b2437b87d5252e0d7c29083650a821ceaa16c80710dd50ae2f482ef0d4550a626d927ca84f0f448d154258dce0d1aa11c32523560d1c0ae811ea8432114433541fa32248aaa0ec39b1555506e2f585b8a8331c5c5565417a46a1d7a9bac66926e94e3e3a7938ea82b1bec3a95411a82247c2a09c60f00ae01d2a08c10702124f4639793d0a81f04e4a06c109020e1bd2a05c08101be028405193c5017e5026231869927d9501e288940581ea04629c1c62b0c72127a252d3830c21126625286310939122e24c848b0c8d18de06d863709a5500e1958293070150060ad811ea3b71054208866723b508fe3ce87c3025e08fc0d682bb017d4ffe319864509414ff635986ad0c8d4fee19f81208fff1ffc3d353f98a220fdc20345ed877e0ec41db8d1a843b010c01982030bda09043e187bd0eee17c410e53f7880e1fac3c553f588aa114c039807106de1c2439b421580de08529f9c31504ea09dc39e53f1889610aa9f7c62b0c7212829f6c66f27314ae63f5879a8bdb00cc2f685eb25714fae9b0811f0e12040a91cc64d24714fa60398314a7cf18c432282b0892719b43868754890b12142498646a7cb09740198041028a47e29f1d28d0f994f862e38414a7bf042c37a53dd81ea045a9edc20b04694f662e28234a7af099c12353d5822a002404c53d38e0e172a9e8c7290de94f3e07f811e86470c8c08b53cd897214e421253cb8106028a9e4c08f02f54f1e1fc8410a78b020406f80c0a78709bc11a5239a4721d4a9e0c271046549ee01e927aa77f171c20c53bd87ba02f41ef53bb89fa13e470153b98c2648aa9dbc07f01654ed616f83e2a767143c08b481181c60b5c40891a48bef1dfc42185f68f771c4c92f92450f754e9e087802ca4231114908421b8406086a9c9c2a704654e2e1c2839707322a5a9c4d1a9081e48429b9c39f07160e6c605536f864a135e1c084d706f94da614492811a5d4d860af92e29a130a241bf4c5987463162639cd09074631ca940c6df07013f0e25585229c430cb41c04e1f84960b9a6fbc0e7015137a60aa813a9ba703840624dc5810605ea6cdc08902f535860dd8fc2995f1c3419287570c660e0207cccaf01f22d1438287570cda0e746304caf81f22d1407c83a11c612d361dc8e2096230c6c9b948ed84be47e2438c3d5051e496c373838287d319549c943238f121e620e3c3df213103e61f483231076206c41e880501f2071c2b191b51ac20e1c1c483850a872a949d18ad687d303e49b743238af2071a10ac069062903e60e385630af24e9c0e385790b2632bc2b181ad107a20ec4208771109a20143d88dd31b36163c9b0929710361d1c8da87050eae03e4319816702d60e045978b3b169a0c6438a85a70dfe21d207cd1b526c2226c1b887470eae18c4324866d1b8a07d40fc81f711d223b45978b1116762a945a6871507d2169c37f84052566170443885190b72150c12f8219042a03e419187789b8b06b46e280ac9bbb117c23f4dc5a71646cc59d8df71b8a316470f861f2501366e3b8889b0ac6071c65785791ba620f42be8d9a9b6b17ec5a64d9b8e0a46d49b48805035a1d5c324866d1b362c846ee8db51bd24a046224dd3a36a374a657c1c70ac616442bf8583195d4e06086937f8a0600940bd4caf835a02b41dc8cae9c4304b438e93ae995f388442087b110761f540d68e77195e059c0b58b3b025a1c7438f87050e761d5c1b2863306be0c641c053398e0a1cda6f0d2d306f533363828756838f158c66681c726de369c41d816f0faa37846be8e409bc306b42bf85831c4a37bc23080ad076605bc18f812d0e3a4e24164c3ed06bd071e0d68ccd038e39040568ccd0ac60b249bf8e250afa4e02164c7172671) (ReplayFast.packedGroup 6 0x1cc03686990d1a0c52045c0e30186022c96e555b81ca12fcaacc1e526014efe22893beaaaf171c11a53b381ee052c0c893b2aa57198c35f440782a2152a003c0350fe21dec0038406a33303a4a954003a332134a000c001000605caaaac0eb09224f2aaa9c01f08295546315863b056146c613b91b0811f02440478646aa9f0244235554d864e00b29ebc20727ad552e34684630cc2191aaa4c65908be15ac23d52bd82aa4af229ec4390a1611c429e8406a68b1d3c9a255478d2e0f643b6554585a2038c8d2554388ba11eaaa0c2f90d4554fe36e86e50e7554f6223842685d7056c10042e385d618ec171553b8cf60b1aa9cc5831a5154de3828758aa6b18cc3aa51b3a84e1ec444e91b2a6974d2c250449d893a128433387f6aa67223442685c0a837192ca0d553181c24c02a97d397284e1ebc44d552d81ce54ae04180a0aa530a0443f55278d121782a92c41d0bd6271a9eec14127b9548e29c8136a7bf04349ef552188ea069ca8fc0790196026aa8ec06f00d60802242c4850145546e01a843923f11e163c2809aaa33112403a54d380fe534aa3fc1eb28fd545e26281d9278954568fc88330a91544e39085e0aa2306b410047a782621e9c41a8548aa1f47e4a86c7b903f54f5607593d4aa1306140d781fa8573115ca8442af855e18cc15c550b8e561bd2a84c163298d541e0e6940aaa0b0084050453d8a7a151aa7ac18d29e9540e2288414aa03112c21454ff81ce028a2e2c7090b8953f607380a0a9f70fe42228410a9f3035c239809aa9ef11d404d54f580f6026a3d0c143035e1e8409854f384f201d2a78c26b06dd4ec60e593b0a9df01e406580b2a9db181c32e86bca9d7112421254e983ca502aa73c08101be028aa72d3c507a65252a71c27323a124ae4e187f329c524a6495892900e9538e23c81a1080e003404d54e18026006c03a54df8022006403a54dba9b6047a1a0c103023d0cee1a0833b0de9532e0f094caa9bb11e404d54dba3da040aa6cc33b0469535e090833d06861bd2042c085010e191aa65c52d299553562e38412a7c311449f0542f84ce50baa69c4ab016553460dd93b6a94b00c4a5254cf8062052c21f94a4a99b074ca05523183c648c2a3ec66328f9532e0ac93b0a993037c05054c7806e039c03a44b7896e13043234f158cba1d9a16dcf1505b6531c2ba85711619531e16d8b290aee36ea16dc56f0ace15ac58442d185a20b6c32354c583c24ec2a61c51d026153060ce850f199707ec66585468b8b17141a748ed8066051c020844311d904be0a180fb035e1e8409754bf81ee06440a5850f28b7516c08b54bd82be047aa5dc4c50849087e1298203043d022e04582d1018547ce0fd91f3022d52e622284c51a4d46c607891b0a96f00d421d91f8a96b01fc0584f358336062479a54b38e1a1c2c11a54b18cda1b6c3ab54af833e062472454ad85620adca55c0e901454f0e31f85ab0b624f0c051806b01d208d41584845908a214aa54c08924814f0e31f93c29ce3033473853c3856e4f0c15a4ed588e6035c04e4ec9828203d409749379d9224dc76a54a7866e086aa52d1f90f32045aa51c0df010202fa728c19f1ca1528601d8037056d527e03d8098a78716ac2d893c2a93b03740678e7082a7054c07e811ea7ab12440514ec984be096476447bf84061efa73dc19b031239ea72cc0d301b639623bcc77b0ef21e1c3ca93d49d0b00c401a8e84a937038c16b83149c8b066c7225499803201640515497867e51ba735c043007e39aaa4ac081018539160cf8e449d131ae44d74e799d12147473c5493830a03dc42a549182b64b8a4d1c1311346151aa47c0ff02451e163c281faa8df16ac2d8946ea91b0084051548b8976109aa44c1430261521e37186ef0b5a16bc29f84b9084d5216313855ea90716ac2d8827304694bee32a840525f5520678485111e4151fe25f93c4a8fb0c2c36048438b5616bc20a477f90861dfa3e4c71b076e3ba411e87c8916722cc45a8074a8f70d5c74a54678072519aa3cc15d25c551de2d585ad28ee2cba3f5c0550fd6102aa3bcb2d0bd62caaa3acaff0bd62bf2a39c5ab0b5a382470885eb1c1951c62d585ad00be017430853278c1a1aea955c6e30db6115495547c38dc61b6c99347778f861ddaa37c271046951b67628efd07e23bd2a35c3030d7951a613c836ea8cf03fc0419240a8cb16ac2d6807100de18429bac70f26e9518e315863305d1516e3cd88350a8d1fde1fc84148a7b1fdc41945358a6a14f437a544184d6092aa1dc0fd02a604e22efc5dd0bbe1cdaa17c2070461507607480a0a71f0cac149837aa663179c99885e0a647173c13991a8a64319bc15b52d382be0472936c0e124612ade35b86b10c8d2ac627e856095571014a1d48b18e2e48aa11bc271046d1b16558874f0d8a2adc55583250e1222c4457872325a62acc9c7510b804e08d255fc65f19992af63a08a09157209a4a204abb8e0a34ba55cc6890bfa1aea55ac65d0e0e181c8854ab38702079c1f14ab18d8a15fc55b4a758cbe4e7a362d26d157e2ac453a86c515862a461eb829c8d8b2ac453a858515662ae423084fd0d8a059c2b0877111364b92362c29b15821b141448a908d8b0e04192941c8d871b1431586c295630a6c5608ab909fa2ac4561871526422ad2558d26d157e2ac4a2d85e9155a)) (q (ReplayFast.packedGroup 6 0x18cc9cf48818e9209fc22e95d6849b09b412647e387860c7c3a484fb02de597c2b086238c4e188c3f18880a7731d0c4398875112a222c9dc565f87860c7c0b78624acbb21b4b2dd1ad247d596633b923eac6b1d1c3af88972c6a2252a7fc08329fd595e0478178acab21d441d8558aca702ac17656518bf21af2b02c4612c09593e31d82b4ac9b132c257564b8cc60aca9dcd3b90ea5592633182b4a4bb19f492e56478106060ab22c0e10181590e2b892f6aacb5594adf86c0ac830f7c0fa90e4ac7f197c3aa482b8fb220aa190c7cb064158ce01d80390699434e1df9632a0ef4c3c3b14fd7a1a641dc0da8fd6ac7b223c97b53ad85e24eb2926d24d10a135f60b78d7d0ab54c2e32a840508be1a2c32f8851107a2134402930b255958eea1a8419089a1aea985c5e9261558e682891870a2245c2b1bd0c5030a4142b1ac875270b49449c256338d0a48aa409c4dd10265762a0fd41f110958c68d692c6ac5f46b49ca48378d1e20daabec68f2af958b63a68697106d4e460479390a7d301b49f4562b83ea05ac852562983ea57760b490a48d7f17e435f55d98cc21374aee5367abb24d9ab13cfe3210206d4870562589ba118c24f5623889a1062b10c16f2b89587e3b983f2abdb023caf6561d87aa4c52b0dc6910bc14e6633694b1273156e617c95b8ac330be433d86a6ac2f00f401d85cea56713ec95956158b5219fc230885aac271a3c1f1561187360e8456d4813a99213223cbc7971025577e25095df094550ae0b7816916910916122942aac1f0edc5574fc3825a1c747e181c8ac1b07d48d1560b880a550ab04c3252b31581e2b3857516915816343885aac07012c02685e68eef19141594321877a4d9a163c1b10ab2189c1634207840e0922120c35f06c20c84021877704811e1603d80d3030e1e12b00c031006a1462affc3a115fd57f60b795ccabf719e435155f980d25232081c103024557de2669542abeb144487c5439a87237762b28ddcabd719e4af555f382da5712af8c021023d57be0e78200abdb4f7c0c055eb899a1a82af4c16d17c94dae3e5884b058a1a8c11c936aabcf1a4439285e28c4b1d2441d884110ea4a443128374ab8b1594ae24205883a0814449559fab3e060aaf2c03b006e0abaaf1c16902de2d1aaf0c389070e2a9aaedc0252bb5577e2738414abbb118c25055db8052060a9c8d3df03051c3e3879390a37301bc034830ca03707d48dc4f67877a07d484c901b031a3d9aaecd2510f8d575e32d885aabab09d418655d397e60be45c255d182ba4f3aae7c399172520fe144883eab9b13ecae5c4610ac149ae33c926aab930e745b842298e1e08a2819d033215606347bd44978912125c32355c78b521c6c11e9566ab8b13ec2af55c3842a56a22afc45f0abd570604280a2a95b52b404182b6a843508435155bf81d202a2adec44f082954d6a9a8380ab7756c41ce8399183556e633d86a2ab6f17ecad1c7210bc5104699195a30821492e012924aab6b0fec20855b387a65622ad8cadb072e2aa202ac055102e134aad7c1af21a9172e2e585cd088a0fe43338410ab5b01b40388200ab57132c24c55a981da0802043c0870141569e9ef817a9b9b15cc2b48dccab4b0cacabc8382970f2e1c1db8ba2ab474c8c03984510462172aad0c67f083a081492e559f804a140a8d0c74709f621ca114c66723524f4c11491a0a647173c9918230ab3b4a3492e48878782221aacdc3bb1161566614783d30705565e1e08764a65b48fc27e932d1129565604180a690bb491c42e8864a7830c94aca80ff23564f041a45595864a508c119806f04e2047c1a45593812205eaac8c6630d81563e3e587d6ab1b44341508f80a84b1b5ca12558b82ae04daa15c69505ca50ac2f15589851e47baaa0c6530df216ea112c67b2a8108461478325048a089410851bb89da46eaac3c6632b0b0a241585583aaf2500aac0c399072e2a72abfc71f0ed955f614286630c8d55ee2258424a5070be494155798046009c0bd52c589e24b12a09c60d28254e1e3a793869bc31d3c6f049cf8b52273a9a0c64d268147ce0a491f2a983053ca6054d782ba535a96bc04d25ad470e22f91c2aa831934aa047a181f61e82495c0d3125554260a19508a78718b49e154318e1250c29bbc0fd26ed4e263339388a5671bfc95950b98c5a42e2ab9c6912ae522c633b88b0880f110c20352bd80924af2a69c0d129a5530e0a394c2a94f094ca5353f9886a4fe2a03c147280d472e39091caa03b159c80e556981d255a2ab0c4bf2ac1555e1399556a7b309cc9ec54e581be5392a6cc27129b155de0af93cea9ab1144a6a421b84a6086a9fdc15d27f5224e33f88928c93197432453cd888e4f329c9c26f272521f6389887c90f3050443c487784d221da092c15b0249212601c8848955f1b1455754c981025322abac15b279d1fde22287f6a92b037ca4a534f889e210a693c70f269d18be2228d268967111c259425b8c5e096a8fbc44523ed47a601d91e8aae71c949985341a68222c2aa6c3292a99516e0a5945aa7370c0c9cd55718c0e4dd2ab7c6070d7555b68d6922a82ff09d40bf556b88260094052556984de0a9c18b556790e61f4c1ae434382ba4b8c1a18340aacb03ac0545563888e12e4215556183d64bc2aafc041028e1deaaaec07300da0c343478316a5bb) (ReplayFast.packedGroup 6 0x3dcab82c18b03423d7ab80d701205206847a35701833a5c02aeac0ed2ba95c0e3269252ae03069c7b956ff877e5bf617c912aade75bcc7c956fb8432044c81756f9874a0ea445956f78cd217ec9e956f58c1a183c03a56f3a1fa06640c39051279e431293fc68d009a011c231927eac0717ec16653038d221c94b0152d98e0a4c0a87fd2d921fd5bc6230932caddf17f4a89564d8cc60c0c94e86c101565932a71c03b29c54a2e13e928aaccf1c5c1dd899eaa330eec92f54298cde50a22e5c7070bf6172a054c0a30152198c0425221809a546290dd2212435563e32286332ccd0b2e1b1958f0595594e11c965292bf257cb7256ed82ae53126a0c45f1a81559e95f854a878f0c6c38183672acd0c861d983c708c20a040b7856107de0c8441e52f78cda0a2494087548fcb15ac97b437589fa1f949bd8375112a188491555cb89fa572ab75d25f248a21f2b74d6d111315b9e38a922aadcb1c6490c533589f64cd242ec65110b91e36b12878d07d15b8e1e288b0adc3179c2f183ff2af54c8e139823287f719749c78837262a0fec36f9322a43319fc90c47c589fa1c543e2536d88c21572710c123291e3882988c71726d91c3e41f83250e1e574498856df810600b29a1d3430ab95b76b468b05074236aab6dc709007600e41a5434d8e120d1c1a1834c96bf0bec5af45cb8e4a1a44b0d85cb0bc5470614491c0adb3159c2ba8b34a5373f7c83f81b521b51efe02187bea4ef1a2c93b47e189fa05bc2b041c9839215821e3c16f08c20f1c3d592510fc21584369929a839321043d881c89b4b02bc6d292c88897112c21356cf8b4e5b3a9cdc66327355b5e32995feaa630734a9856d587a23482b69c3cf2cc10bde17b91f8ada3213495656cf8cae4992b66c3c1077629e2b65c3c107762e6ab64c6830d0a3222a2ed45d11315b1e1d08b0890c70eec43153a1877e4e82b62c17d27960a2415a53ab8ace46543b893aaac0b0a04b0256c3a37204ea3f1c71d0fc55b0627d84050aca1462b5fc45f0aca13ec32a84050e8a169c57f8851256620f441d884d100a216c40d92ad08fe11ec33e851904be110406b814b0be950e6202943907d10a361468522a47b192c2b88405247a5892b5ec71523355aee33b8764abff13ec2b3945eaadb17ac44942058e3208129b3c5eb22cd36666cc8850a61b4fa4949c0f109e948f691e95f6a4bb5714900d2012c4942ee35a8646a0374d9c4e24da5907a20349b24da3808a010c92e4da18cc220da6ccd2ef26b93646341875e90db55b44364d7b88c24c326b7c1672b9921fe1de901a84ff09fc43f4d5f80e201bc308873c8eff1c1c3bf4d178c0e1b0a3bfc68b0e3e17222fac77f0be92ec60fa90a4859b57fc6d18d7b2476357c6c888510ee2226c1668d171b492bfe428943d07d10b36aff8da31b2235ec1668bb115fe05f42b4816b218a164c2c185910af243046b78d5f099a368438f865f0d163664880963b2175345e1668bb1272e345a214c449085149ae17c926a8b93197430394ed2202172435d92930e715ae6096908ead6f13ac24c54f388aa53ca32dc56d0cb5361e2b6932c859b16146c88d6f08c2361c1668d5f0ada2bfa6c3c5811b0e161c2c28da51ade4c36341932ca38715cc9864d99880610143148d988cb7196c04b91c2ad6b0bec93556b386361c0c43956b18eca407444a544b8e2e512ab57c455135d0b36aff923b1b450836134820d059a091ab56c80d09615aae1e08b048f7f094c3df56a980f202c2b53c13b026a1c8ca0656a5a26e40d4288912ead47056c08e56a18f320462b4fc39916b95a76192874f051e56cc1c0808f02f55a6e0539595052a0e029a4c28f269158f63b8963ca58f13f496356758d1e0a14181967505695a661c4838715515a563309694a94b03d4a525227a44e50bc2f148378e9e20daad2c2932b4957861c595e08d7f197435f56438e2a59c21f4c6ff07d14976389925cac4b1becb2154d98cc25892956c6ff25594e9632b93a48417082ca6c561b8e4a586ab4bc4eb094212649f784652a065162b4ac4eb0d815a4e70c856916795a4603896908b974f5c2e54e1b89f613e470d56178cca585a821c50b20855a4603484f4ad1f100c2f49304a4d7193c935568d87120e2c5ae568b95524e8c56d552b860654aab44c65f0eb55a1e1c4838515a15a161c4838515b14dee3f0925126f551ae331868f28d55a0e34684c8ad0319dc35046bf8d121afa4d1c147134559fe26884aca6f74dec2b0470d8e1a1d629ccc74b27314c3e987922aac6358c4b385291850a1a3c18182e48fcb4a4444e87e50ee213f4915861f0ac159f634782e68abf15b42af567b8d06339ab38c6832455141e34296708a0b141c2829042acf30a1417356778c6218e435e5675a9ce0b9ab39c2a30552191ab38c683194959be27586c2a7c716a49f18ee8aa531a14a94440d8cce493c016840d09355946144830ca77313ec9dc53998d324e62a1fc695287d1c9e20195428bf31a2439385f90bc1507e3449650a773159c9dc86150c36507c3a9566d8ae25982b17c56902d658bc3af4d9b83ca366ab35c64d0ea559a6192834d01fe508ab33c03d006e128aaced40d02790a36ace8826848b0a3412256658aea598298ec2e304da4c72b31c1570271594632e9650acc319dc9a0548582da52141ba55d7a3de)))) (q (q (q (ReplayFast.packedGroup 6 0x10c771501583624a9a738c0db1ce13c260f780be9e0b5b64b494efb81f6268a777c46d082d074e13c91ea821f16c42d78047010200b437786f103a607340874ee182fe1ce276fc14129493b6e2d585ad1db53b76b4a89ae9db71ae4965451989f21462742cf091db63a1490f4edba69e3c22760c0e705d53ade0c78e7c9d333a8c0c98e4a9d2f3a5c6db856f1b613a5e2b685771bcd3a260aa93b085ab012408282d49d0b16ac2d795029d0715ac5e84e7f8aca15c45f147a7828e1e9a737c43f0a91399637186ef1ca30124026853e9c7f03f49204e39abe2028271bc37306b62b72699c02128010b562d885af006e5b7a134c26905aa463a65bc079013131f616b923098df05842a24bf181ce2b0e0b095ee94c703848e94a5981b607ea4dcc3bb18f9112e22581af036239921f3c04700960bb20ebc3b9075e2eda05cca5903ae02e41a983e71dd626e477a41d783ae296631686db0eae35541d08af094631b8c2d585ad0db65c3439c49b98b5a16c4134824a92ef25dc02586350c7e0f4c95189778de226e23aac0e105d5112e74a81bb1cd1104ea1595e9151d02e605c8efc869318b436d875485ef16b42d8826d04950b962cf873a83af075c17294b12b750b96b08969f1a15075e36d80b90de20d1c2d585b103ae017411994b105ed075e3788977089618fc1a4838103ae1d44b6e41d78de218fc225897706920e042d686db01720d1c8de86350826325c6d594b12e3e51b417382e503ae0f7a1a4ca310692104eb4c94b12d190d2605c86f12db618fc1a48c9706f6104c1f1434981721bc4b6d86db069203fc92080890b5a0d1c8de86350c7e0b9c176971f060252c46d58b5d07a62fd49bb82eb03ea32dca3d8eb2946302e437896db0db60d2407f92410112519c2d68347237a084c31a863f0b560e841cf8ac316a22aa4173865327360bbc5ad8a590cea5084aa049778b5a28c436d862d0ead112e2d685b10576093c4bb83dd1dbe08f4225838b070e38fca588c6e92ef18fc37883810b5a16c415d824f017225dc76e8edf07c6073c1f68eb292ef34cc15d80b90b5a25dc11e8a6308260f8c5f88b571df607d41ab8eb91d320554ad44d33857602e42d68d3312ee08f45318e3708260f8cb858eef24da0afc7374e378c7e383637883809a6716b42d882bb049e3baa65bceb703363944a338e8288970b3411e8c96817302e465b844a997701c4039836e996f4d3c90f4cad9d763acc2e98ec094e329c47944c078ca61be4a99933e94cb16b42d8944094171474a8a444b889602e490f444b889602e431a862d1416114c35d4a0b82ca282c22580b90c6a18b42d685b10b5e1b6c35d86bd0eae09d4078824b29c2537c02b802d24422994538ceeb0ba63c4a4dcc4132b310bde17b8a7092ef26e4532823d12ed2966b8b8b5a946338fc1d08b568897282c225946f067e51cc7848e931d1e144c2c88f24941702e479446e99e523c242da8ed68897112c2d685b104ea092c05c86e30de21ba42d586db243e15442a692d71e523c2476b8eeb1e26174c2da8e36889702e437186350c7e16ac31685ad0b5e3ca47848ed71dea16d452c8e391c6e1a7c17d82f9243e3c6c6368cb702ca4fd48cf91d71dd60b9c2e9948b1e25104e0ba817724810bde1d088fa817318fc378862d0db61d5c05c95d1290102e636d862d0eae09e405c946528e25c5493d87351d26384c1d08b3283c73a3ca498eac81731cd405c8e8903c61b8c31a863d0dde16b40248047009a2994264853f14164a2451841e38b5a16c413c824b0c5a0bdc2099725089605840f1444b85ee09e4316844b00c6015c9cf836e889716bc2d5873501723a242d29503082616c418185ad04f2092cb92862d0db65bd41b6844b0eae4b3cb8d444b8c7a18b436d844b093e1d5c2bd444b8c7e1bc48cc83808827104c39a85ab0b5e540cb91441381723a2430682790c6a18b436d91eb060e51f43ab8c07073e32ea17bc63f0de20aec17b837b1e090bde31f86f115660f7217ac1e7070102e630687350b5a16c413c824b0c6a16ac31685af0d825a5451784f30826112c05c8e9723d60bd417b8cad047a34ca656c5ab0b5e183431a9695082609e431686c109e616b42d8824b0e6a28bc22580b91d2e47ac7498e0c85ef16ac2d7860d0c6a5a5420982790c5a1b0427985ad0b62092c39a8a2f089602e474b91eb2e450bd67428ee71db63b847718e7f087601140a58511195a152c17a82f710653a5e2d68049137229944bb9487047a28c47738e970a3a3b8a05cc63504f218b436084f30c7e450c05c81e386de29d4a0940b98b5e183431a86ef04f218b436084f30c7e450c8f585ad0b62092c17282e7145e1b8c37886db00c64054b9383df03c602e49d357278c7e1bc41e9930107015c9631a863f0c5a0c1c17380e50d813a262d585ad08aa3a22782c5ed1e095c8e7498cac9a673a4c6995721a9be0282b8fc5ab0b625c42967d2cf074a0e4c668548187025b72749d4811d1d399e7498e67036a3a8a124c26d04915c76032806106195c6e63a83871b555c6622b84a4ae2f16ac2d68b570bd62d42b8ac5ab0b5a5c4e036806b0c21112e2d685af08955c461378232ae1f0384100570d8e76115c96554a9820a52a2b85cefb1dde0fc475c564d8d1e5932b84c54d26715c1e319863b0d795c16b8290a5032a) (ReplayFast.packedGroup 6 0x45024bec39b126124ee2e68505130e24ec28285cd04fe00e401e84050ae241044be898d022623aa4bec27f0a0a58944429191007200f42e684050ae241043c688a700c60194acd836f12f20cd48a0493b873625f242bc6ed10ae24ea4c5c6770d4525f613f86ff006e00f4498897d0cde128c23189852dae25fa282c987134e261c4c585cd0a0a29a44db827f0dfe169c453871707760c6c9168875912a468452145059342261c4c5894f130e09fc2e686ff0b4e229c3a28063007200f4032836f12661c5c1dd831b06ce48b444b88750a0a45124d3c93113222686336875a93171bb4b448954930f0e5c14b85cd00c201941cf8991130e0c5c4c682fb134e09fc01e8405225d261e1cf89910e0a197c3ad85cd04fe229c031806506de25e41dd89871316497c44c884d134217a495689a7a47625f24d0c68f0d76167439e49878e4217f47c245cd8b9a261c5558e4d132225361cf89308b9b0e5c2e68949073620b452945cd84fe1c0c453803b007a2aac38385cd0b9e199c2fd8e4d134224ec4a689550ae2269c6564e4f8cee491a726c03b007a393250fc6ff2d7d26fe1779224934300ec01e89bf0c52173c334894e9283010476f427f84fe229c01d803d1342284c3148707143617342e785e90cd2250433b9247246a566a13fc0370076393c4d08e5b04fe287c72989d92b1e4c844a083a9119d394e99f85778aee233a13fd23b13b2233c453875b0cbe286c33b866d128200e401b803b012e3e4c7ba8f470432064413f8e529cb7393c2b1933f143e48ec4ec88cf1cb620b44a04e5b806e00ec04b8f7504320e447294e598e4217f439b4e57929e1d044a64e4f910a464445389a10e2e393c4a086ed14360eec9164e4f9c9e0e1c729c9831d4226f2727c3a3119d26fe4df89489c7f117c2b5932c9ac301049844a278b4e4b024e8c3b92c1926fe3768a4e922f408c7b7818d2141244619b90c891bb0e2cb4248d7a132358483248a7914e2742464c6fb0c9a57fa453c71f2a8e018c03088a7119e24440fa8201007200dc00980110afe05ec5068137134204b496a48a791ba1c7c34b806300c2004c008957f0afe161c2c183ad07aa05ec1008917114e235c46488bd116e57f43f1812d127b1b2c41d49178ad226fc48b81f50712242248bc039122e24f24dfc16d02d6242248bd0a30b2238fa46ec69700c60184009801111ba55fc2bf858707aa04dc513817b0402245c4df89a5025a07d40b490549c9343b4afa902493a327447248e4f105a2562727c8f90746265a724ce4911f13936383934c9c93274453783a7132d391e20280971ef11cfe39f90fa93a3391c53793a312b20e1c75089d09c8f390c19286d89c871c24b194e3fa142144480149c193822aac4e64e3784321594202910e9c3b1bfc97d4dc3899a4d9a6dcc405233932b6326926095571c2cb0b482d850a19b4a5047ff8096011c322863905d905d60ba832d2b311fee0df94b48f7b0f041d98c9688430344a8d4373854a4c92172c71b27c5080e1018af684d31c245638705047f0e6c5814203ad7a2bea0f4c6551555030e00d8120809f030c2cd804e821f0b6c792404f8186013c06486f10b5616c40f48269047e05841018037021e474a101c203272609d48e442699d0a100c31e862d093637dca7394b105b63c640688e74847f030c37186db05c907a606181e92801080ea4e8e6d01a23bc20f4c0c3009e032474284030c7a18b401080a30b2a126a061c0811d89013e730804f0b2e035c78d404f9cc2035c37186ef009e14fc2be93a71e35013e7308081018607a4101823f009e166c74a423f8b363afa101ce85080618f431684a30b423b12027c0d50196020402780531d0a16ac2d6859b1cd23ad475d8edb04d20fdc28e8cad0842370c70e87fb080a20b42a341e98186398406b80811d0a100c31e862d093e3af474d8f0d1e2e14742ca8f171d0a3c6423c850b1b71030e2d685af2a02487a040c0531d0a034c06692cf010239647218edb04d2397c72793b11cae0fdc2e980c31c8e556c72480fb035e07a421087ff291107a69d88e570a3a165c72d40c381a602049678e591db6397c0668e4304d2393c9d88e570ba607a402394a9018507a674285ab0b5a00ec0f48a4a8187020406992cf019a390c1348e4f1cb23b6c72f93b11cae174c31f86f10b5a39241c082cd06e6030a0f4c5b51c99030e72982d72ac1020696780db01924fd47388047010209a477280c3047e080c0f483e51e0108fe2d885ab27263b44a338e8b294e0a5c8cc420381b64fd474d92cf1ce209a477280c90c7e1bc475383810312080c71b8f008407020478440c381b64fd42d892cf0b564e4c7688e7104d23b941018047006e020492080f3009e032431f86f10f7a1f043cc8e3f1d3608fc78082d7246202fc061858d07024ef271fc03705aa38fc73d8e8b066e045211fc04f00a203241ad823e9e130b5c78453f58b2e4b3c76d921ea76312ec9d343758e2e0c7c1ba53a78b5a16bca9e41e983d20b5c05f4edb88aa3b6a967c0d91de94a9e21991f8a54710dc8fc4c7d81c631f2944c1ad13653b8e5328ee2a4f709e493d519f96aa467c596526d964e2cb420e8b16a33f159c5a14e3f809238fa8c7c43f09a64abc2a349f38b5616b4308869b13e5450e0d894d29df706bc77d4e9d829e050c74e4ee3808a)) (q (ReplayFast.packedGroup 6 0x5a02bc27f2e39005e1798056802b0bcc13f897305f21a6c13f806100ca0c54179821914de1c7c529869b04fe005403280670dda1844348933105e60864537858305e60864537801700ce15fc21246ed85e626dc032827f002a091c4b9821914de579c52f85eb047a4452284c82505e60e6c418806104fe1bb428446458c8a127a42bc6fd2cd520b60dc81c120c5209641282190b0e265a412c6ed131a09fc4ad82f900c2019418a8011017e240c412897f015e3f6a412c2190b06265a376c2f30dda264402b866312991bb6179839b00ae198c41846cf9efa0a848834577847a5b92188c59110a21cdc41e85e92da10bce55f86ed24762aac10c8061002e019403382f31446276450d871f0b0615dc4fd84f5142e109c30884cd0bd65c248ba841d14190bce376923b043209fc0308065104a25d44fb8a6b11f22aec4ac831105e61b3a412c6ed24761c14555827f00ca019c38f85830aee184439b8541105a20944b192b312d120b64e992b313fd20960328aab00ce1c7c2bb861100c248ec2c184f50dda00f4343882513be28fc51d84051b8515de2c1827f002a005c03386910aed209627d871f0dda48ec3828aab00ca019c30887372e12150495989ef13ba54944f546eda4762aac10c827f00c601840328067254225ac50989e5146a160c50186ed149e13346cc858712391bb6555821900ca018c03080672542160c5018a132476279451a856504fe25ac382865f0afe58fc2c385931456247455c8da5083a292a367c037007a391a2bbc57f084a4cc21e4c56526150b162b492c8843309fc0308065058a0c54af283c906e2086441282f9077e09fc0308065058a0c543678aab0eba00ec01e83dd2206449c2bb88650dda0e1c4a446ed8c9616d4adc4577879246441c386ec8793086441282f9077e09fc0308065058a0c5434283c90eba00ec01e882d1d4215dc4e0893507ba266488191270ec216d4a2e482d84fe018403282c5062a57944168931073222aa416c06100ca018c033839d072e22ca412c27f00c2019416283150d9e00ec41289c91d4249244c68397129d20961628577070e253a3efc64b077e1a14941923524bd1b3e36782c504fe018401d80650fbe0c5488347df87920b1453482f904311b3e1e482c514d2086417c83c9058a09fc030803900ca0c5481a86cf066e2642367c27f00c201941628315007208641e48a692dfe1d7401d870923560f722e6c9fd03f50b161e48219077e173413e868505e21b3c86988990f960b1455f82390e82297c11e89b68d9f0f2438b89b70e261c5c2e6829704fe197c55e89aa8b9b0f2455f89550cc6015a1c6c5fd0e422ae42ce873684330e3410c457784fe0184284c0650d9d0e3638483c904fe25cc01c803b235625841c393a3125908661e4827f12e6256c10c896d0cbe22bc13f83a3125a09fc1c694a10512258210cc69b04fe256c1e48973155625ac030803b00ca0c54284892d04320bec883450984fe0184032869b0d9d0f262bb83c90a12173413f87df12ca25844ae83c52cca22ba3efc5770fbe26641ca88b68fbf0f2428488250b9915de1e485090b9a1a6c2bb87df073e24cc412c2f91049142637b86fb0df214245094825879217343268677006e00f43b083cf1132598442585632b561a9a3efc5cd0d360f242bb827f073e24b2376c27f10ae24b22bbc27f00c200dc01d80650cde0a2418a82b287931bb41df83c91d4220943ef85710aed1f7e41287df0dfa1734b3083a7116d20962e689d913361becb3288c28ddb173413f896312ca589444291912b3625721e4c5cd04fe0f244b1896512c2589444291910dd90f262e683c9137a20944cc86fb2da50f261e483951186233c2e686770df615c49a088b68fbf17344bc89830df659b2376d6e312b9173637685cd14351bb637687df105a25f242bc761126520b63ef806300c2019403396f88fbf1bb47508e868ddb198c376478d8d125bba376c75100ad1b3e18a95e48b9b1b3c2e686fb04fe25741df8065002a091c01e86290e8226a44d586531dda4982367c5cd1361173e11e96668b9b17342e7839b1309173e1dd87170df6018c030806500ce4ee418d83a1116517361c58ea1074222f2282d20110a10f1e27d963084ff09fc453803d078e14143768d271d4217342e789b714d2294c4e687172b36169c37f831f10e9173e1e385051d421bb42e7838b1391173e28283c7114e3a84766828504fe173c442926923221f7cacd922d13321b343678eed116e52144d245cf806e00ecb12838b264226ea2e6c82d0a0b14141e385cd064a0e741c388bc8b9b390c1e34509807600f433385ce8a0b0f1c7508935071222aa1e3c27f114e1d142e685a70dfe261c282893112661c5c1dd831b128a13ec8d083c7112a08e4acd925f1cad141628285cd00c601941b788eb10ae226444a884b0f1a142441689908a13229c38b827f0b4e1d1401d803d06ce5acc49d8509066e442249dc64b007200ec01e902b206e16d44c582ef2bc923ae376827f007226344d8836711d6044c81c4857914e566c3c6c82d136d14162828563130e09fc2e686ff114e4cfc44291910f1a215cacd839b12f1215e13f88a7131a26c438b83bb06364ee451f478d8dda25f2282c98704fe17340318039007a0194282893b0dda215c49884050f1a15c4820833506de) (ReplayFast.packedGroup 6 0x1d142d489b52d66263c9ba89530b7b0e74478458b8dfe506a1f4c033006a27a43468a510dfe0fa42df89f10bd251621acc9b50b065464536433991ca281c4fe858b0b7a28b44da835914a217ac5338a1d0f9e1f4444c83390a1a263c53687090f751f3e37f8719006600d4426928d07d2170490c89f10cae08f4b378953060625c21acca1d0e0e0d642868a6d0f771c7c39b450d8776590a1acc4f9083a1c6444c8897112a4a3494b92512432148c28f83590f7614349638a408f771c642d491a114810ce6019803106ce0c6c38183388b7b27f44728a070afe1cf42ec8a6d06ca1bdc3848713131e26d4019803107760c6c19c87cf232259c22c5c8e5140e27f43dd88a50b162944383877f0bb229b451689b511260eec4be458b9406211c8c88821112628b42de858b124927f64728a070bd227fc5288a0d124a27f42dec9b50b7a22649be857f14d916f60198035109a4a342de8ee90c96195432b897114ce27c44a98a138d1e0c0cb4a4a0d93fe29442f48a0711ca283442391911042162e4da8893145a1c6c2c58a6d077659c2506c5e9140700cc01a85bf0dfe2872500c1fd03fe01d24ffc5e90c0e1eee53387bb1369272e449924525c91eee50388e5139624943dd858714d91eee4728a07139624941dd87bb083a160451649cb8e3619fc2d489ff14da1d14acd8899112a212c92389531482287492884fb2b9a57f4b598167139620fc4c749ff8afe27f651682051481271e33e841d138d27ee0198035006240b42e3903e9237280448d857f1452081451949e98c0e3c524efc3650e7925fe1e7897e88ff00bc01a845f0ad611fa4c4c035006215042a6851709f228b24a5c56713ed239651c88e513be29741cc89890e124bb41c482cd073a252c1cc89890e1e2924017803313d212ec50a49f789f658024f7c7152c6109de99382771349207637d856709f6580440e8805005e00d432c8ddc93d700cc01a89e58df217024efc3a111c927761cd838b19892766a5383370f821e6400349d38e32107433f846109fa4a142564977a2e611cc7c44011802225da4e6c0112de9272600892208eff00443bf440d80221032114c0110451270600891ba937b004496249bb80224af24dbc0112a9905fe008817e936300448d849ad80224e1a4d5c0111bc113fe00884fe9353004485c49a78022419a4bdc01112f5269600889ac932b00444ca477d80221df24cdc01123192666008924e932f00448eb499180224742016c011005901d60088074930f1d3c0be46858d0a21b235fd575130e039c07680ef01c2073c4c1899107c60f7c9cd83791d220b9c8f486bf2379264600881cf1306261c07680ef00b21dfc361947d02fa55e49918e90930f1c244c389910e3e166439b4991839e0f7c5618954930f004438489872dea0db40b191e7131b1b9c39d4987839e261602d820092ff08f44bf49838d16584a4bfd6e512fb4914b2146ef8b4e1c0418d88728dcb1bbc37286eb0dba56723abd4b30ead25e697381c1037241ba4bac1470a3a12ac8c743c98dfe0f22481c045120525ce3a393348b9317249eb47bf80661efa4b6c6552c1525ae37f96d690db1c5443649698e8e58124b2c6fb2bfd258e331967490271a3440946758c9619d2284c4cd0a1125863a79348884300fc21041d78776075a4aec6392dc1256e37f96c0840b19fc10244bb8caa50e2003c141000d11a607284ba817711a405d495981965aa24aac70926a5253e3849344929b1c249ec415f82ba057c39e42c783660b1a4a4c70927812516047920e92771984b4b49358df64ee2409c463102519d633a92829087210c8ed49338cf259fa498c7092cd121fe0b5887e925b1c24a11491d8c9e57da00ac1cb26ed001e07a8114800b11cc003878701360014006801492130a9c8cc490381b64a9a1d2c3a515b5107e1d0841e91f313f4291936511d7203441348cfa11e3fcc0da90fc9187423c0dd8ff2917b06c47d648b7835e423a36bc6d70dba14fa459c851287a4ab2457d4611dfe09dc26e86610d1a118caec849b01d2100c7429233106e0c322e4c0110d1e46f439085fd28d650bc8f487090b910d2e384834a915714b49ad48a782ae5a9a43ad29510dd005e330878d0e8216b412d8a091572005c10691e5156d21ae00894f29063057c9f547f5819a405220fc39b073e2a4a059c7910fea02cc006841e904b03d4a61464184e20cfc88593fa897712ec06045d58baa190425646ed80221b9439b953f04f2354a05ec0bd0d320f4c98346d9950a2f442ba8be28bff10e422091628a13117433c84ac89d30b0415f911a868f3f647e982bd1fc50bce38483468523055c43587092d4d077e0ef8d4c8263051c09840bb852202ec049427f8e0a17a42f587370e420b3210cc66d00cf0abc15a8065841208d2031c01100ea05fc13b873880c3004407891b11dc1015e32e860727a500ee0088049236d00e68a98f7f08e6452201bd35d25de573200bc6610d1213a42ff86ba802b00d423984392655004e2c184248023005c13f8011002a2582008c27f00c2005c0318039006e004c008803b07b6005448488bd040205e47b340158716005201ec2f9222d00ee2c38017002a086436c40179d42142200ac5090e1200e401d91ab05e6273400a803700760e1c1578954802b142402b82f3007a349c00a8a690cc6))) (q (q (ReplayFast.packedGroup 6 0x2b742c3857f15f629ec57c80af0e3a04b447c841b083a55cc16649ff864a2b744fb8327065227f455792990afe161c166824f027a2be453d823d025a41c24fec6972afd27de19289fd15ba583c19289fd15ba27dc37383bb2a8e2c124fec9f70dce27f4aa383af07622ab24fec3af076a2bc24fdc71515c927de4fb83b3075e29e24fbc32514f60ee456e433d867a47524f8d0fd03563dca4f5d0fd032240a24f2c4fd26364b1a4f1c2fb17f9275e23d88988d4307fc186447b8c9e212c402847b2d1e1a821bac16f06e90b2e0b080ef10d5088e27e855a844303fc6e24119815e1a1c1b182cb0fae189cb564051828a03d419981188017001c3cc87890f82088c1108051001602624e3c209046126d621f87a6931318f431a84c88ef300c43bc4981829e332a105c5c704160ff437a497d820a562a4b8c51d01ea516a4a9c6952b6d252e7d99095036a415a4a3c4cd0cb5040e9b08102849713e438e9378841f083c1254943824e3c8c0d781b51f7924fe2098bb692731c5c38987151a6d152e21f854a924b171ca1b491b8cee59ea47bc31b0e2e58d2474c461241909b6025826d00e90b9618d82e48207040ca3c92e30e42357a26fc4e309be01d2472c6ff0e06341a2ddc6ff0b75236e390861091ab42b4860869f218d0f9e319862b07cd0d7638b835c919b1c842fd9226918f17a44ef4847a1c616d486e4181a9be53840c048298d0648acb21925f0e2e34da410ccc90636344a312c2dd2576191a01ec829118e30544238c290c4a00f46368c5f189e20844a448c787322a8a312caa30c4a31ac4238c29073232bc60a48bb8e120c94a9a48af8626420a414cc6b0c4b0e84551403d8afe315c62f803d1806161c2c18b6b0c4a310a01ec587183e2dac2c18c43007a319c11e8c5f0e365684457403d8b060aec94c88bb07b620a401e48c19bd2420a45dd2990576398c2c1929907ae2dac8f487250b5a0aec60f874d188620a405788a51fbe0d9c60a8709064a0d2c418873a914b031c062802300d6091a01ecb6b188602bc15d8c1f0e8200f4634830f05f244947ed8357018e031483d802128a520a660f83b70e3e20a41eb8b6b188602bc15d874d114a319c2d688bb0e82579c634830f0c0a0be4148907b1fb64c4c06290ad01c206bc86b48bb96d6307c3a6826b048e0a4401180c71f5e04b4457c57f18ad00f615d874118d20c3c01e48a58576174411e93551faa4c4c06380c52152008403480e1026a43440d79074913f13f4190484f899a3662312c69709fa118438f957f24b60eb46148c1f02de0c7c096871d0ac224f4312484787122a8a414c2bb101e31a418796fc9043500c0b387092b0656cc9768c1f180630dcae2877111361d8240fc06906dd20761dc831b0e8e13f409688730fa64eba40ac24704d609b439c40b7816e0c04b3c480388361e321fec45107fa1052400c27504e20aba242c085090915260a384350a3a15223f2c0d729e9186e30f861b2ca91f46a7c847327ed05ce07d81bb02e51f3e2d587070de919ce459867325651d9e33493d28d93117c2b685588caf09bc17945db8e4217ec38387388b831c8492c45bf8e421e342fe841b0e6e150428f426788be1f942b59418840f099c103438d8cbe1c141c6968889cb176c8de447f88be4cb219cc33908fe13922c5c7230a9a440223fc8e50b1611fc1d088e888ff195c23f85c10bd21b24a2c868b0b7e1c4c6c88899109a1d9c3ddc033006a194c4f2447f88fe00cc01a83a111c223044638c070716158c45788ba8b83129c01980350f761f3c32986f90b82211c1d0882111ee224c2bf88d48f9f295c2c3891a8f7700cc3898d9111322134aa0876787422382364c47f13c6194c37c89eb109e207c4a589d68caf0e8438388e9113e181c3bf85d911ee2334b5e88d48b7f0e8447b45bd8e3e1cea2c5c58b074223322c5c6fb0ace27dc979966a88ff162c32c847f100215ac402888d2cd6117c93486c90ab1162e32c847f10061fe44f5881d073e0e6c1d088e914222604ab8893e8a2f09c41b744e586720e8446d44bb8bd2081219cc33909ca145c91d802f0066333433686651272251c25d89428a2f13943828d2f127d1396272839d11991396272923b073a2302272c02f0066139425d91b5073a2382272c39d11b50d661dd96308673239445283390a82153450e8a2d0e320d6453384e512a6165c28b8a5113d219743bf8a0714da107490588291136181c35d90d30d1e25c228bca1d006600d437f86570b824be44c444e591ca2294272851712f60c242cb86c28a2f13cc18586c289cb22942a983e9140e28742a68a2d09f215042f4860f139a271c4cd947d0d1629b21f4c66309ca27343b34359943a153451684f90a82239401a8e85006600c42de895306b2226444b884d1036162c28b8a510e06263c9ba822f0e5240bc76c883086b323941f48359140d0fa6472854d145a1c6450e85510aa61504253841d08560fa44c48819102a482a1f4ca1d006a3a1401986f70dfe1c0c528898f26ea08bc39489fb1d9e0d0219cc8e5067228741f4857d14590fa62c18a6d0cfa00d41ac8899112a2134946884b07d2299c2c58a510b7e17a4923895324a213e453687130e8a16a401a8e85006626d41dd96b31dd2263c4b8822f148221444f894090e1e16141ef8eca8b7f13e42c18a6d0e26) (ReplayFast.packedGroup 6 0x119420a93e1044e100443b919f1452290c22090ff14824b6c2f781490ba621847c54e57951a2a1454088c914fd112e2258e669ca73c94762818b1d5939364f58185033a43124f5c9eb2149390e33782b49bbb050c0a6907e9b8725dc46e8c0ba7160e746054c4f9f9e12ac8884a4986b60d5c89f4353a10641d41a9907e945b292462781b11459313e7dc81af1f5526de19b91069287250c66248bd8b2254dc16d85910b2e460c2cc85830b0e165c2c888bd178a0b6c4db8c4f05ae370a627c74d1bba22da5e2c2db189e460a4dbc8bd0b22161c2c185990a824a644e990fd26b6390a45ec5912a6e16643a685970b221c7c2a988bd05b6300ca7385870b0626dc43d91f11c9a377245ecbc5117926de38f82db0e9a26dc8f68f250681393601094aa9c8f3f6483c81bb2155230e46190c485af0b5c9384a399472435c4a1c3ed224922f645e8942980f43f40c490c49807301c601406381d2018a34fccc511aa06bc51d87f10d3e4242721ce43216e06dc8304e4383664cda6f0d03520a61a7c8254d9983623f924e9ca7f189e2a1454189d315112f16a6d862d1e321d6c16d4bbfa30644ec34f91888fd73d843f581b1035e3e9a4dbcd99177e22f45428a810aca29f245ec8bd136e40825dfcc4f178a15cc2b48bbe9bbb44ec34f8f25282246225ddcddd17aa3a0c5dd4d37948234dc7df81b520c1377673f8ddd177d2f165e284cd1775377673f85671785370e9ad887a9b33460c627963721f9354e17c953a9447252c34f8a41144634dc39a83f1216122f645e89429a6f06c40d78fae9297252c69b81b1035e3e8a69bcfc10376418a697c0e300c522de45b90fc955741e4ad790aa89d35c042744a49a0d23f1c0dd909e8fe31fc485648b7916e43124a1d0bf2092061487a48bd833a062c805487b9492250c45e8f2289d321ec87e434789d20d1c55591289a0f40d40c290ac999741247c6818d217d33168e790d6995b41b40e08fca98d731ac636c19b033e3cea635cf63034a405a634c08301491916319864498cf4d3c61b446789320094233934a98bf0c94b4d4c078312068c6034c2b87120e841ce8c2a98af01048424c4f94fe133453e4c43830a06647ac4c378c5a18f424d4c29883e2a9c1cb8ad895570b0c8894a618e9a4f7c55595ec881b4f7c20649b78322427a488c9b723cd1cfe1a289110e7e2b4a514c041145129762ff8a5d2a1d29264a1905e8803100452448d791ae43d243dc87b201e061c7a24a039406298260fcf550332401a60ac38907422ed2603c19f1eb9300e7b88193214530067a581991ffd2ede5468ba3873629da5cbd06d21c206f485144e989d20d1a5b5c199033a3e2215bc62d0c7e0ada123c02b048d2d7e15282ab0c8d2ab68de93e695570f5c0bd4aa38c624d8a537c62b2c9d29b65378a6d1e6e06ac8124a6f833e066c0d18f4494db06a40d28f7094d711242154a69831a3db2533c66f0941297e0eb8b97076a2e8a0c1d4e129be060a3bbc6310eed297621e843722bd244648890130662406201fc045008600fc7e84431a2ea10c48b34a29808a28a249ac3770de9003e49a800e94af036c02081432a36543246bd0d50d3e43ea3f5cfb7036a416a3bdc2f916bd17fe06d81fb0f6e1ee43bd89030bfd003e46b800f1f62070482a45b5a042405c34f9026806700cc2da843d0fd5293e0208a4e908f211c865491186662442529c03f1f5929467ed90ad037641ea525d4c5215925e686b8fdb036a41ea3f8d0d7035e41ea205c9791fca43940da9082800b11cca7c80050f0e17cc3f8840a946b292c51a4a4f807e3e82355c0db0d551f4621c87d093b340a486790d113b241ba525ca4b036206bc7ca4a4b9ff206ec7cc4a49a3c2586a49ac00f126a06e40db8f9e86d30d5c1b444418882461421b917688831104219917e9487290c52480d701a23cb2524cf6d01963f1a521c0d301b603347974a41a14a3f340dd906e8d5703347f646a98d56184c3544a3f85f60be460047d98fb2210251dd0c121ee06bc8454a3987de0fac86d4a1d8292287251acf97200606d47fb4a33809a111403a4a2d836a4172515c20f237a471a514c03f1f5104ce07a8132944742440da8ff4943b052c0a0906a9437050c0a78ffc925f0bec17c892e942f01149514a1585be4f5a508c6690e0e46a2506c0352655281e88c825522491b9629986e49407067c79a49d7899a275a4ffc89502d649442ad4977a7162b1c1c38a92926b416484c81b51f69003e00781bf036606f47d0400f91ae06c40d78fa4801321542888009001e1f4247cc4cb11f225dc8b048f988ea11c47c147d78b2a54da23cc4790fae3e4c2388f868faf11cc23a917088f345a47c7847923051b3e7ed84ab2265097612e8261220d0ca697086ce864f0c941938b030dbe4bb45798afb06522bf457b86e70dbe19ca194c325064e46d45814327864a2b741938b050e2e27dc18c8af7126a2bea193c325064e160c57a432793fe0c9456e89f706521b9c18c8327155e0f6434b857f14f604f457c8afb0e3a04b427e8a030a46106c47c841d16020b3432686790bce4bfc11c82df0bd20d8c7d787d70956515247cc71d09fa04b450186df11f216fc1664a03904649444e28af691f313f420e82050a4617a4411945924a24bac5794327864e0c9447c4119847a107408c48f98576)) (q (ReplayFast.packedGroup 6 0x225c44a938512e53b9620e85d49dc317a44e54edf82da572a463c8c72b8d3b2e3178a10888311047654ed98ece43ba768c28f2ca13b3e34783032b213b362b6847e9d9740647b2818d212d18e607482a72e4118c631886390d7532b63738738879b518c93942619436287481141c184ae098488b40cb879a032c7e6410d821a567a0dec1bd1fc642040dd90b4837b07047de81bd1f5908261049710837f32b40df90de889b1134ada41bf995a42840df8fc89d7b4aec35b86b12a8905460a3814b02a23fea75ac4350886453a756c2c107c13a9e398950a9d4342947e681bf21c90f961f783e5225532b665690b303623f82656c1b303723eea410c0f513450c7618e8820836f06dc65696269d371cf439d870728693a1e289904e886f110c21b91789d07147453349f193e2067c0d18f928e7f1cfc87e819b20a139c638a871715c90e961d28b5c8b6b06a40d185b49cdb03ac9e5495d8e422572634c0eb18d139a637d86f90dfa33ba733cddf195637e4698897f1c150f2e1e583d11a31398e33b924c9cbf19dcb2d85609cb754bc60e4e57ab022b3268fd06d21de147487c4c2b8cee597228ccd1f0a312ffe1b68bfe880330ac2004e4d939a1cda6fbc0ff2cad137626e954b2bb218ec15295909bbb08542a24dc588c220e641c96709a5f20fc0f3933a971718345c54d078cc6498a601c6310c721b02264c68d09ba132477f4c01980241b2277c09f09de300a662c68b2b2107060df81c120bd319e21b843d22c11806347931d0d79178634486010bc12e5e6338b96836f33140db81b51fc5331684081b91f59319e63381b7035e42d2633d05f0366420206acc6721aa03547b84c6781b2034c7bd4c038cc2300a1e3c3cf0e260f1a264d5450991315e78e800e98874eac80e861f112a1d92182c305060e01d260fc309061601d25bbc3b5077e2dda1acc71706b12c465888af098074e0c3604bff86d601d218ec31f063a32f21d2c3a515512f166fb8f929717181caa989cc94e329c45264b6ba28e0b423bac0471a5d0b3e326877485830b3c16c8646857b424c15e82c11fa929a65348b6b037a06fc7d74b6b9f7e07048304a699fca420c0dd90b694cf21e405987a294bb17cc2044a41820a3712518d15d211e07047f9432b8dc60caa1bac3c506e928b63a396148b93012c2e44a29828250123b5c0e70ed504ce0a081329437052450d460b8e465c22116c60b0459114e33d936a80c3114c03043fb8b560fea2eac67f0ba920b67eb882d1f4606dc7e04a23a96256523dec3bd0f7927ae1d996aa93b3011462b49d3a08a42f40c68f888e6744ac83d8355224905ce03f81728d571aac39985750ade37624a1c0cd01b23f623b3cb6b0ecd24d69e294a329ce5324231939891ab48b491a898a917b052408b430185f20bec5ff42ff86020bfc03a47679e7e0684822422d845a1d9a353d4170d4d21de7cd8f31031a3ef240ad70518051daea4694008ed3341c86b46d98db215a42b78bd48e7f06a40d190288e671aac6ef85691bcd1aae58b8b230ace2c6a06ec0d101ba3f6a34fcde1177e064446a462b8c4a469206bc0d501ae44d22ffc64d0c9e2c4a233c19f03363d1a232cbc307362e2a220cc1f030e061479e440da18a41440c68f9285530aa48058c43213d0aa61548c43030e3d02154ca692041089e1549577044d0d1683d81b722550ad63b489348553089c2c3817d044e0aa404185910b2e161c38f874d068a1ccc15a8c672b4d0ad61a2873505690d1611385870b2e1644154840d01061c7c633874d068a1cbcad343459cee160c2c382a9278a089c04185910b2e1664a65869b2af2492ca75961b0672093c2329569283a484c14b8251068a45141f690fc868b119c22081a30689119e81481a913b1119666283ef128510362c382a90e3e089c3a68955056a1cbc041959502f64f0c9ef42b5844e165c2c882a92a6e4f2c16d80e9177d0aa62c3822702fa0aa439985510b22165c2c3871f044e1d34abc924b1e3a0ad424c8c6708ce1034ade42b585521cd473b87330b0e089c2cc85912af21c7c40a95e70b06492c53695372626154c2cb94cb0e9a150434d954f05b6274c5df827508161dac1bb830f23923c94b3942a9844e532c2cc85970b0e160c154869726261644315875b27de1dac2a982db2de6102c5e242a98b32089ca6585910b2e161c2c1874d0d3655fc15a86db0e0a1c1c3978a6d02fa492c73b83792b7a395c989849905b6553c5df8647061e0aa439f844187da4a6a15ad57f0b32161c38f82270e9a1a6c39c817d056a28c4a3642b5a7be0ad21e6c0cd01a63cca195c6db28ca1ce215ac37726fe4f42016c32b005904661e68118844f22f42cb8591044e0ad43b4874d18ce20c2218c5ff2a1e29742184345945211046ee86ab2a1d0ad6113874d0e3e55fc31a8830844f161c9ad88bd0b32164411382d72476161c2c193c505690b5e72689eb20a2062c80842b59a6e395a113c58726b622f42cb859127de55fc91d8499089e160c2c3859908ce18bc9ff869b09d2395c11382d7018e030434f8e7705be01ac39a97190cce171c15a834512ed089e45e85830b0e16642cb8591247613a472b869b145a288c51a8227061e39dc200d5e1152e0e7c58142278b32164443d8597117a4fbcabf923b0b061264317844f27fe11b414b8a672642) (ReplayFast.packedGroup 6 0x413487c81991f21143617786a889ab10cc26a45078cba55ba207d49108190fee3838609081d0e8e27e8e5e82ef05dc1d185071b9a0fea1d1cceb07463122089c4610d06158c99681131e1a0e5c66a41139866304462584cd0226164c825447d88fa14341d18ce68a1b19dc17d850d0a32334c3648db28a3314241d18ce28a1b375c7668dac88fb31146178c3d0a1230fa00bc5790a1a005c2b1857908fa1464786839719ad14663418c61186a315422e89d725c911f628c847d0eee0e8c67f477785f63c346e48cd70d935bec08992df206911f67008df31b7611f490392e48a3331846098c35007a313462a84cd0e06044c28c450d99ca31046f286c91bb2044c17d90352b7e3d1a283c9691c210fee63989691c360fec4a3839919bd0fee4728c1b18ba30ec01e8113099a1462195d2e3024651e41958029004e104408141a187f6141c0d0818b1ea5141e85581871ef50fee84a90d5032a3d8a114c81b12b505de63283a31a0502d6a478a6c8023161400840a78aa205fa00bc39919fd00462c385bf074202d400895b31411004605a85bf2b660e8400b85bf016a0f4c008874f0452029c6f18461123a1a0c509929128d60c0c94e957d2c9a08e42f494e70eee202c1a7921d283e21f471140a787a60a3c27e81770ada029c230837f1de2059c6908561235a14320bbc71509fa0f4c14780110e8e029c2308683258e20f441d880d2c9a0dfc98a8ef102ee0c641fd8507144e0d6466143fb8cba0fec23588368a0f0d646a44229874212a41d080170a0e1aac2b48e0f0d0608a2283c017074216fc05a8d7b0e2a13f46748def0cee5964b2e81672b320c647768dde816b0e8400b85bf016a141c697839d18e9141e41c85070ad237e42b685691a5e32ac64e8661157a399a41cc5071072378c6588e2508c20efc17c8d3b0e2e34bc62d830f0ca2217a41cc4fd0e2a24cc41c8cab073a3012655c4fd0e2a24cc2308f3121a5217e779885e9073118499d883f075a059c41c4933873a34bc62345078a0e24cc6f18cb1077e1d9444a9251058a37e2499c5072de2141c499933b107e0eb40b3886c816b0e8450483a1016a12a61cc8cfa816b0e8400b84a9016a15a465583bf0e8e13f438a8d5308c23cc4b214d5399d23a5c27590d3112e22543ea8d292cce1bbc11e8ded0c9237aa254c017074212a405a4933873a311a254c507014e15a4707822988c224ca05ac0170742141cb7880a7873233a200bc5bf074238cc6f38e19148a1a0c6b28709064a005c008828f02ea0f4cacc933b02ee318c05382290d1e36846a1845b0a1a226461380b51c5d08a63848e330e2a291471892e51132225c946884b252e393c2f482291c5655b471786950e42170427b894e814f318c7198dcb014e025c6a183bb1f01005e6b28e331c321c546f38cb521a622646a98d4312fe38bc00b8e33196a0efc34190cd1a5e32d471882f910961f2c631830f04fa4a2c3288ef310b612a4b0c4d71a6760c3c8954d539c661c5465a90d31132212c6f38dcb073a354c6318289107e198ca5693d71a8625fc6b4c7411c5d35961cc8d009aa749ac7184d1189d619842504c27883a203494684b12ca65b92516c39b1a0528261cc8d0a93731a54a89493389fa3cd4b2c491d99f60e8c62d42e98d2a0ba2364cdb1012e31022dfc5850721142638a8e6288f719dc3c743918b0e0e241c8847b0a122afc6d4450988f60e241c889330a1235a46bb84fb0ad20d646884509a476247438285090d062822284c4fd0e2a35c46ab86c910761dc494b889b0b7e0b34284925e92672afc6c9447b871211ec1c8491d88c2117c6ab45098776343223dd23b08f635d46b28d8d1b0213342b98d97259220f4402880d123a25b428484031266367a23dc47b137124ce20e9603260911ee33b923b0e0a24cc2308a091aee356c2b482c5249a20f4388847b0ce63612504cd87265a15a46ac49339b0619dc91d92e511322014504875b0cda35e46ae8933184d282640285631af2357422e84cd08f625b46c749b98cee48ec6b38d691aae15cc23f8d6a92d338146fd8c531b8213f44a349338ae611f228cc4050a3225b223dc4cd08f5211623d883c872316141c8478f8e2a4c3a1e6c70907991a767c981a520a118167c0915d034e40f2121c2430c0a568a1e7c2810762354a1e6cbff0e750e561df89b88723161c1ca83cf07423cec1c883891b1635cc27e8d1906b215a46bf43919c32379c6ca83b52c862264946839118c6198c181946b14120f321e7c39507420e246d58d73192a36546c584fd0e2a34644bf83cf059a58c400b82da879b17a44498e2e860b21142dc40b58e82090c8e58e590aa625ec4cd8305016a0f321cac587072917be2b792c7047a257a267c7070e6d0a0e20e867f0e3216a427e84611dbe20f441d880d251a4a5c25884ad1266224c28f85230d3a133c2f7955f12d228b43c7828301610e5679b8f3d1b1a0e547134f3d9e7a0e246c54f3d9e7a0e546c44ecb8bf63b2c2f24f3d8c9a0e546c192571ad13cde79b96dc9e770e246d54f3787420e246b98d950d0613f4230923f1e6b4cb4798c89524a2065c2b0422f845e5bda797c4cd05513cb61ff954e9e4713f41724f158d26568a786d6b5285a11f2784d1ad24bd3c062b196889de300440ba83d31b424e3c3ff89988007034400193b69ddb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e40024429829e17321b4c2f72c690d2638e881c85ef187430d428d8e320a3216ac6dd0dd9085e0688974821f095c1b440c3886a25c205cc3b12405018660a8a8d071629ea004c0610b360022030ce850806018461b862d0eb6043a030c5950011013e02d80c28013002476283ed1df9002616a80090dc61b6c0b2873504ea085ca4b804f01e2299403089c91d0a100c2d585ad0dd229c2027c0090e6a3a142018217292e1b6c0b282d5017200d437185ad0b6216bc2a6855108521dd47719441287624dc762804f279e112c1a48430842f18b436d80090e6a059416a80b91d0a100c37186350c7a1bc42d585b10a26471c9c985d50946085c03086bb05aa002405c855105ed17562c880088a270b5400481650a890d260a18e9e842f3a142d5821685ef3a142d585ad25963c947948e8f0a2651da16acef507de3b1215bcb4f07162bf20f1c539027502060f6945680131b8c36d873b00123a14201859303c602e4371863d0c5a1b6c39b82b718ba1d6c76d827906da128c4d4808083c71b8c36d873b03c600240ae82b7899602e437185ab0c5a16b436d8737255617a476d8279135e28bc27589bd11ce399446c88cb118a1c6420e845d0ba9085e47188d3080a2312004c6e30db61cec00495d10c5a33340049497042e0adc31f86f10702100210bc00902ba1b8c36d873705aa38e400486e30db61cdca3c82f7065e525c10b829702a6013c1a48ed70f7e3baa16ac6350c5a03a462a40819d0a16ac20f8e57169e101458940098012487c31a85ab0c5a16b40f182d5010224243608777135d020637891c70101078e7628e8503c63c821a4ce9d0691085e742843908763c5a004ce851e4210ec05c8e851e423c6c74780091cc1020605c8e85006a100c2d58f211d263b1476b8e8f0876052c56688d11656020410b92a89313380c6ef8e0b1bf208145ea47c381f22a2a3bbc7c3085e02e474284031e423a4c7898e8f12e23a7a26ac27305e50d2675f81471d2902e605c84d50692301226ac4d5017302e431f86f113120e0226ace85080618b426a85910b2e1d6c61b810e89ab135431f8e0d0171135626a923b144513561a48c5d01064f5416a8261009e1b6c371873b0e6e09e47428403017218d431f86f10c5a16b42d885af0af611b41bd82f5140e466448491f518fa0a5c7488c5b0d364c9c18183e30afe540426a87771cfa3ac475983370f7d1356735804f1d0a00d463089f31e1e3b4c7398ee704a613524f9c04f1d0a13bc4f985111cf131860cd8e8a98b716ac2d68cbb135d281e1a48c5d1d0a15ec236808327aa0b5437186db0e6e18d431686c118e65c54a32948329c60cbc62d8e7d1d763afc5038e9498b70fbc0cd8e8081731b6c63086e30b221cec39b82790b26316462d8c4b069218d43168c65188a054c0ae811f292e00846668c7301d2393460a844b293655fc05c83c11d7206247524c738c6a18fc31686c12e2a2812632cc59069239ec75b8ea298c331641a48e5298bb1b8c31a85ab0b5a1b6c39b85a50e76115476d8edd1cd9316e1a48c59295e3a6262cc17d189716042df49898dc61b6cabb95d10e750d2674284030dc61b6c2ca85990b360d2490f873b186e09e40b08c591896039c3b594ff29ce26444c482db1d523c6478f8e8d1e2239d428884ab1bb205b46b34c4b8b32487c36d86e30e7631642ca8e850806166c61b834918963da40be4c4b9896525c15b840098b305842cd86350c7e1bc4316837b07020bd456195a918ab1b04b8a4c4b85b63aa472e818d1d1931261539446988b006c02d811e988303a41b980a8987f05f49e491ee8c03518c3004a07a80e4ae49fc44d5895613524c6cc032d0514ce29d8533129d0d5635790ba86a70d4c1aa898c8c8718ec32186331bed062e7578ec703163c9a0e0c1c1140d06e675081b903663efa60cc2210e7d302e53782af1546488c11a4c059c8a392c0d28e7c957b1abc35a89449493198c34595c101d651f250ed11d1492420a48ec01702f9246e48e891b20511d9e76c8767203e069c7b54a1ba9b2118c90884c8942f5c1cb2544ef887e4ac473742b384b2285a10cd1b50431082e41c84ef04160aca4ebc7230a9a4e724c6c35b223125a636f898c85eb0bd41bd469d8d3a259e0d581a91e8d245e48b8197035240424a3c289264924ceaaa8466923b066c0c790a488cf119c7b981a52051246e0c49010922f41440c790c491cb3d5c80481992139061e0c38916833b40d486b819d227521f615e912b222e0b0c7ed485f8e4654fc29f48398c66259a124c5dd049100ce12f803282474b8c09180692a091216075848484c3286c130480b9016395241bd181209214448b2481f990615bc63f466b8cda19acaca4261943a09840a38ff8830f207c7a181872019207e0cc81851eb5202e4058f39030e4012405c199030a3d423bbc77721e610ec8744777887e10e487546c9887e4aa2354c43f09a64abc737460987761c5c961944a8917107c60c40178b02005a1cac3b507290a1e14384fe82270e64089447d8712302a00bc587002d0dce0748373091505de035881e80cf19bc0334017802e0042089c3890742333a00bd23b0b0a2aec8da8017157e05da00bc58515760e6491d91b50e961c1455f8ccd2a6e246c3168103002e11f4089860919b633c466083bb0f1d182662c8cf88a33) (ReplayFast.packedGroup 6 0x2a1c177901a8b5f002438f8b1914fe2b845a68acb129e4e0441f84c9873e2a6a1e2c57f0ac62a0458b8b27258e20ec3b887d5111e4cfc1cf8ae316562a745a6870f15990b1e59d8b010fc62bb2112c6fb15ea2c6453f87e315c1082e07c857b0ac6082c5ae8b3109f608945818d7d078a2a32112cb3116ba158c1128b590cee0b1c59192c91af61dc459e889b2b2e25d2163c0090cee2cc427d85850afa2a3459e95970e2a226444b884b252e0b1c3499233154e393c2f485c10e1216ba163c0090cee565c44c884b08c61d3c5aa82c70d8a50244b08aa70cce51245a742c796aa19dcacb889524a2226442587cb167a4cb430b86272cba1c541e082f90fbe56e48e282c7169e17a42e98707271243c2112c74f166213ec5ae85630cc22ae43098b5516461c4c33e8461259258c441e83ad07820efc54686c50b020a3c3478c271679082e07c857b041608942d8856323361c4c26486611572238a264d6bd099216ac32496b10b021752264c5850afa132454145b18af603e410585b10449192659d9703163116c63a785b10cc22ae4309919b0e221c4c8808b1f12d62d2a309c5850afa0dca2d8c5632d7a407444a85b10b561d9430985812d99184e80e88952d7a2cecacb86488b6316142be8a830b621f0a112cc550ac6089430986170c9a194c9968b2f1656162c5934225a4a62c5c2be8585164e2a0438a87c507821bf437c8c37159a1c3c595420badba15ec07c8b330df6158c112857d0b022c944e28771111e1b1c10587748d8f59ac5ad42258e9e2ccc2b1822513d60dca112c0090e9e13ec37d8b5b203a1934b3587c70fda219c4b28885164a49a42c29395232a2a3c30f82250d8a50243634225877a089417c85e9058e1cf41b283f28c931934b5e8a8324a6161458c44c989f65af46be8af8878b16142c08b6a86e70024330858f078a118caa5868d1dfe132432483730fee19121e2c0090cc2163c50d868d06e63bfa07cc0f9078a1bb22e5d6291af103e607c8587078a03e41d085830afe379c0048e1917c61c7c73b8d43196a48243d687cb275a0e646318d01107e4e044a745778496485c44943c581f2158c1e283a10aee161c4bb45778b0e1d1c5ea85830afe2f2c23092c9107a0e645c9800917424a345ed871f1cee253c5c293810aee20fc5f78b710b965b3c5f443cb8e8e2f3c5cc8bd316f63c8c5c643c581f20e842b1858302d6282442087b10afe06b41e28e7702fa2ec21e2c16b03ea0f1443f8cb10c7a320a1e2cde30c7a54e215ad3810569071e20e8da481f30e841e280f913be0f2c51a8d95076a06b44fd81f502fa071a1e5c3a113be03e41e58a358b022f8a1e5c3a113be03e42be8de70e4600240fa874f07320e746808c630e120c944a7883f0a6214041e549df81f20e842b189df146a2254928857d0b022f549648bca946b277c07c83a1078a25d62c0897493bf0e841e280f90ac605ac2be8a090ee2226c9cb8d391a510d76774823d0bd2277c1ae4a09a6da4e546ef49a98e1e26a247bc77126b1082e2c5820b09511f9e082853e8ab705ac2ad44a9864a135cac18948878b03e42b183a11c66384c378857d17ea37c40b581f5259221043d883991a164ea400487090de22fd4719857d1be205ac3a783250a620f121e5cd9b26650f165fa81f51aaa0ee40e280ab26650dd63308ab88417002412d86610e461c2439b873b0c1a0db45ff8c1f013e082a07cc009002215ec2c780f90cc2096c77f868d15720dcc50d40f98af600442b180f902fa0e841e28375146a2f8a1e2c3cb1c6503e60088563078a0e8407c8d650022282433b84a917aa2e4c27d870311ee2e82254c16b185612a21e2c0110b1e158c1e283a101f21f9c1ce8c628fcf0f2c4d4867702d630ac6fc8d3b0e2e58ba1e5ce2717ea35540b581f504464d5c31e43c580121d3c99d940907c50dd61e286771c4a2fcc6d3837501590f161e58bb517b62e840b683c510d90f2e0b583cb10da37e46c58d3b09f61f9a07cc0f917e531561c58af6986f47fc37d839f153930162c28b2296d72cf45918aef09fa0d62538c6330c761aea532c68f2a5528d60fa89fb2149288e38e812d169a148c56c841d0e1239645aa4a0787162bea4fdc16b2bc636524d7c6d305190ad6004874d056923464d788d093e72c6c5738683289527ae1cf839b155234bc56d48299052497c58f49c9a6da26be9ab887e93530e84ae4497787122ed24bac863174125c6189840a927f101420e90e68fd728d428887ea926f0024331883f128a4cea471c38b059923460b5822326da157422f8dae9163426c84f84731e9d215e997936c903b03fc6cd477782d624fa3bac39b15b51bc62c080108ddb0e841c48d948dd3059c9b746e3997a08f467e447f95f62bcc23f8af88db7496c36246c7873e2aa2071d2710012038c5b5463f861e20fc6ee463d8772468a31ac3b515b918b691688b113f516be44b88950faa1dbc2d78b3d15b22d34577461d80121cac1a1461ba46e57aa251d4e7094517564f585cd876a29ea2d8c3c12d7516beb3588570b5b1bec56645ab8cee1a0c59045138742573a251cd37027657e409e444d80121cc445341b9875a06e2065c0950195112e23e8976821f051408740b98cf602e2121c69504850a8e240844c84130a8c10444318ad648bc93a86c708be1b34b1e8558800b)) (q (ReplayFast.packedGroup 6 0x15e45868a8502fa1d2c38285830b7a2c6c453859313ad0ad614d853302fa07d4aee829b03ea05f42bc874b1a2615fc6c1812d0e0a15fc38f87370b7a187445384a325a90a6e2bc8563056a1a94111cb0915e629f41d9816f0afe2b7c585812d0fc6088c14d883a8d4b0ad42bc85630d4a2a2c540845f0ac615fc382871f0b062a0c53f83110cf213349638845150d1a9633586a505930e14b108387107621043ea87b1076605bc2bf86cb27462b141648ace8d970ecc0b78a95153e0b2618f812d0e3a0b2431e46a5960209a43278add0afe2be4428883d1076212c3ea8b4d158e4e8c38f85830e6e2a5c57a85e905f61a92335caf70afe213c9d18b10856b0e24335839d16c64e8c1cc8b8885371c7c365403794360d0c2bc8757169639dc01b857f05362e343ab82b5073a2da215ac7570cbe1a2cab28b4b056a0e6466b42b58eae2d2c1cc81f5182632f463d8cf705e2025c0968f492d863d8a14dca1b0af21d5c5a582b51762286c1a182b50afe15e43ab8b4b0ac6213c27d829b15922b7c5858703169a0d249c287d28537158c50d857906861d5c5a5857f056a39dc14d884f13920e5c54a8a9f169a1f6442849c99526214441e85830f964eb4565484f96122b345718b2709fa2d343ec92e8856b286c1a185790ac62d7c2bf8757169627241ce816b056a2104ae2822318650ad60fa816b0f620e64604863d182100de73b85790eae00dc4278a85168a28fc15a484f8af21d5c01b8b4b176215e401b8b431cee0a6c42782f1056b15e43ab830f16961c1438f85830b7a1cdc0bb9469018a055c2bf8d37056a20b2427c757154a2a644278e770535213e2c1884f15352d0e3ab8b4b1cad00de2bc875716962d0c2bc803716bf0e743ab8b4b07322d8201bc57916be0e743ab8b4b006e2eae1cc8c0c806f05ac3ab8b4b0732305c2c18e77181e2fdc266803696bf15e43ab856313930e740b585831cee30f44e48bfc96230e1c54e4ab7871a0b32335c17d2c550d0e1a18abf1435104692595790821150e1c68b570e0613ec3a38851162220ea1a1ca1b0cd62d7c1a185d51436150c53d838714e64e8c1c28a768a87158c2bc854314772bec1c38aa127465a1a4ebc4cd1475150e4eb8b01070a0e1c2a149d7ad76225492889d702de30ac9ca936d164e15f458b49d795e6214457b434396be2f3c1a1853387122eb21a1cb5f179e2adc5af8bcf17a605f41a183b502da14ca1a1c17d0af21d2c5d2850917561c8c4eb834312352f4e1c48ba8979f0f04b204b5f96be2dae5828385070e5a2a5afcb5f27460e641c48cd096bf0e741c48c2c8cd719ac50d85790eae2d2c5af8b6b17672a641cb8ac896d715e43ab8b4b16d62ec65398b99872e29da5b5cb6b171b2a845bdc39715a12dae1e0870516d61dc444d925f2d762cbc5a987210ce636d439b4b6b90a2395a5afca1b0cd615e43ab8b4b2b611a9626686790d4919ae50d85790eae2d2c3358ccc9697560c4a44b4387320e746094757ab0619b41449369295a1d5c560c06b04de5b124a4d1b5129119ae3198e21123619ac2334949929232ba499c93312352af61c58af89573492caa74ab787122eca530c7191dc929262fe946a946b3b4432442e1a5e20b843124a2381ca4c0250dc59301f114ce1ef90b6801300242994a0980122af2503c00927f927ee0048c4086ab00241aa4485801212124f9c0091491190e004864293d7002475349df80123ab24bbc0091d79137600484dc92eb00245af49618012341a160c0090581253e00495c08c57002431549458012503a471c00914c11896004862482070024081429180120a42453c009114d125e0048496914b0024a83488b80122582418c0091b41204600496728fef002441840a9801202a21a6c00906991fb6004969c8f8f00249c847c5801248ca047c009011d1f0e004962c8f5b0024a044775801255f2045c00901150d0e00483428ecb0024aa546f58012253a042c009010912de00484b685a3002416846ed801253a2372c00929991b1e00493de868300241a0433b80120cea362c00929ad199e00494da8c93002455b4535801214d2323c009281918fe004940a8c4f00249f6461980124f4230bc0091021170600491a48a6300242984525801214922d8c00923bd16be0048944890f002432343c580121bd2190c3c124bd0b1e3269680856f1c8c1e6422582d64db2105cc392b36307207cc5630af603e41058b4716520894503857f166a160c58d8587150a2b9c37d871f0db61a1c15b8b452cd60be444592390faa17a45a687370e122b4215bc66124ee2ae42f48577168508962b18b49140e08944429191056e2a142c289f2856f34e44438b1b0afa2cd2112c39f267e2a845a0839b0e1e2b42105c00901f215ec2b1820b0e9a089459884fb0b0e160c2bf8a8d16462cf4964883b0faa4a5c1638b0306420e141c38ac115b22a9c34b93ed15de121c3f18d270dfe0ada163c0090afe2cf42c18b230b0e2a3459884fb15de288c125812d0e3a2d345ac8b550a462b643928691253239dc20d8709129e1b6c2f385bd056a1b9417c88a50c7e252a112c20b0b0e158c07c820b078a160c2bf8c550df613ec112945f12d6193403082b70efe0b1a1e2c20b01f215ec2c18587078a40743e9857f0e3e1b6c2d7896b12ca186432687c30d160a743bf9695075a) (ReplayFast.packedGroup 6 0x29c303859112751aee5778b5d167a2c8c4bf8b548c73061c27782a88c6323d446f88d3275623ea07cc0f90b490c2691d89a712f603e2053c7012cde13ac31886ef1a2203a4330849b0d761a3c31c872d27a6029c3bb830912f631bc39e4777aaba105401294fc8e5b03a462440a789d60dd4b3786610d761a3c31886ef1a2203a431c8709014e176438081f328c20bbc93b923b284a0d94aea91d30e5a00447b4883f072a5b74414961f1139029e39b80a70e7118e6b3784eb0c621bbc68886610936017c00f863927a6105231cc05b00ba017c31c4701acde13ac31886ef1a22198424d85a50aa61544380805d003e56f431c80568e0359bc27586ef0b4a154c2a88c1f0c623444330849b01d225ec13793d3082a0094a0e46ef8b221cf4377805b02c200da377c5910e7a59bc37785d90e121512377c4eb0ac6198435d868f28c249dc91d87010dde00442c747018b2251842759277247616542c780f90022236447d88d32d7a237a377cb3d075e2d745918b4727760efc4f746e988ea1e1236ac50f0a8d1b2e7ea83571f5d1b062a682268a5712e4a9e448dabb6004e2bf801284ef14ac2cd82770d750fc62ca859114350f66323813c84174b24902896c82df0be417d8bfb041630ec34b816f07b255fa0b7c2fb02de082c2bf8c3a82df0bec5b28c1d07720be45fd820b1876031c0968c3502de308c1ea88af10e105be27e871d025a0ee418f816f26f61eac3e9863d07e20d7a105c2fb15320bec10583891845082e17d8a990d36082c5d5889524a2123406382f917f61c8cad986f516ca13dc6188c350ad2156a246c2fb15320bec36a8c3509fa1b0461792e5112a4944230856102ce35ec2b1851b0d96123400846d585f6308c17d838915311b2e17d8b650d8230bc972889b0f5e225c3ea875d03ea30745a694270dd23032360c2fb186a0bec54c82f917f60bbc1c48c23244a2d940b581f51cb512a655d939f0cca56cc25440c79616031c1cc8cd4818f031c6e393a318660e7458545ed806e1692063c3a11615023699e808d018d0ebe1d78aae872b17b41ca46a5802e29d4378448d802e22ec2df43af8716510a1cac395075d12062468481090d02ce06884ab0165104e2098b050eee365a335c83905cd197e2c880368c831b0c39a8a388c570e6c676424b97c6350c7018e191a02379c7178b4d1056092a30bc3db26e6198c18187750c562ab4b3c41c78736334c66a8c79038e33622e5c3db1d9e4dca2d5ccfd1c2a38a438e84f9169a1bbc3e942e597ae2e3c5ef8b7f09f20b922a1c5a70e020d22299c3bb0d3614cc4f4857d05ee2f0c66e8dcf1b8e1c0c2d3834885ef1c5c98782f70c42264c4c78a1f1a0914ce1dd84bb89f61c5cb188db705ee33a2251c6d516990d7618d83bb0e2e226444b928d0faa267c1ae82391ad111fe0698980875f32141d78c9686d30e2c1cd8cd086b33b3c3ba92bb25390c168ff926106090d0e1cd839f183600f4188c7090ce50c1638b8d3e85cb0c6c46382e485931b349a142b590a21dc444d96ba82d31c8c27f86f4806f0a6c01b8a1b02d228ec55d8aa1072e0ad4568429b806e161c14d408d811a121a14dc563143615e401b816905920a6c1828585071a160418884fb068613ec49c83b52c622c1c58f867d261d0d0e57a835915b90c4657b8b17165a2c9c1da871309fa58c2182cb05162a2ccc2c28b25071a16045ab8b3f0b5219fc9638543107a2204b45429b86220b240b48037143615e42b183430b0213ec738829b15e62b7c18f83690dfe46d4587429b89f60c142c2829a860b19dc284847f070e2a7c9d1838506090d0e5978b090cee117c9968581164d0c4650d816905922daa182cad70a122b3a164ca1b157e0b2217bc70307760c6c27d82f7261d0b260b4803714362aec2bc82b517660ad455d82c90b02161473885ab249a395a164c2b5157656c215ad5d703ce32ba14dcaed06b22c820b4c03702d2312a111c2f913c505a601b8017143656cc53a8579157632bc8da830f18be24c451c864108cd00de50d822302d22ca41a18037053615fc59a84f9150a15e4586865f0d1605f43a585630e0a1c7c14e877f0e6e16f430e8593168258ec2f494570d82387430b87ea82d3088c50d80370af205a41c48d5c82d3088c50d8343006e0a6c0b48bd10afe2f5c382838d0e3e160c3bf873717be2f1c5ee85e911261bfc32a8405060905a650d874b0af20d0c01b829b0cbe0ad40be82c902d207d429942c994360d0c01b817d053615e411185cb03ea15fc6c1865f0d161c141c6871f0b061dfc39b82cd27e235ac6c7963b127d088e01b8a1b068615e42b184a30446128c1a18a1b006e0a6c1648a810e0a1c7c3bf8311150d0b2650d8343006e128c2bc856309760b2433544bb8946286c1a1803705362bdc134871f0efe0c4457e44a3943615e41a18037053605f425184bb174a05b42bf8bbd0e96197c15a8705071a1c7c2c187370b7a18745e093f11772107447244bb8af20e242bf8d5b0e0a0e3438f85830e6e0b3425d8d568947286c3a58579068600dc14d865f056a05f41c484a28a67197c34585790a65128e25186a50e0a1c7c3bf8311175d1a9632f868b0af205ac0fa85338b261dfcb1d88b0894715fc2bc856317520e7461285930b063b3c6b388d119150ad634589f32ac90a6e14d82b5168a))) (q (q (ReplayFast.packedGroup 6 0xfc13a802302ae26f413d4023803e176436e854d0e46160429f81870afa1c24305803f04b60aa43a08423004647641528977041a1924796800f08c9008e00f85d90dba1c8c2a6853f0afa1b7c39e860b007e096c13d827509e6092c7688f2d08d60e0c01191f48553007c2ec86dd0a9a1c8c2c0853f0e7a09d40c387090dee182c2c5803f04b606f415284b304950a9600f854d0c1600fc13dc57b0b49092e2798a34830f153400f85d90e7a061c3848c6e837b277471a8dcb1ba236fc5e18cdd1ac613ec389867d263d061e00f859b0d8500e61cd8cde803f00e401f801f161a06f41d08dca803f007c2a68187049600e42c085fd007e0b6c2be827b1ba236fc5e18db70e2613ecb6a963084f700fc2be80390b165b1c1d08b0f12d62c1a125c03f0afe00e40de8dd507422c520dec01f0a9a061a01cc01f0a9a00e40c3d6890127165401b4039807e15ec2a6857d05b616042c5860d0832007c2fe857f0e46096c125817d0126061c2d2964504f61ad435780ed2b52253c16a81550a7e4a3c4ef8039037a297a13dc839054a039c13d42a59072028c13dd6490801061e125854d003e024c2c0817d007e15ec2be82db0c1a1c8c12d84f30d72166c1e680c1014620540c3887b176d024e011858102fa00fc2bd858b0c1a007c30787230a9a096c04984f30d721acc35683cd129e08d41578400812715342be85fd0c1a00942138581003e169404981610551024e306860f139a531cad480e1180620e4049424b807e15ec2c5860d0832007c307854d0496169413d830902aa531c23c427b803e15342c095830afa18342fe872309fe0a9413d4309803e00fc2bd854d049616942be860d0bfa1c8c01284270a7e1b5c42f86f305aa26ac4d682e58d7e05da125c5812b0600fc2a6857d003e183430785fd0e46096c27986b90d661ab41e6894f1816092c0128021052a023c21383810de625a44d9853e8497153401f857b0afa007c30685fd0e4613fc2c082a504f6166c40a86b9007e0b6c2bd857f04960e9213dc54d0afa007c306860f0bfa15fc39185a52c8a09ec07689a51da24a02152d24b02f6109c3f3427b90720e041bf919707c6260c335424b8b02007c27f854d0afa18342fe85e90e46096c279859b0182061c29f84272d9a492c4e7887b1511061e2268a3883070e741cb841f15b1029e70183a11651018e2b19689007e0b6a00fc60d0c1e17f42f4858b0afe00fc12d8049008e007c00c805900b615f42c0846b014e092c031859b0b26281cb44827b030e0a940c1856b0ae2283a0c1c87b036e0de40c142a58e8a276c4ea89ed13ce27842b392c90d0616a432988e880c700fc2c585e90a9a1604125857f014e0124391804d0a7e13dc2be85fd00c616942b182a513aa27b44f087132c620f444ce42a58a9a018c2d28563007e15fc2c585e9014e0124391804d0a7e13dc2fe82a5075a0b94974883d0ee2213444d925f14324ab452642e5946e28f450796e924bd0a96031803f0b1617a42c0824b0092011c62b424b921a244c48c88b3123d018e2a68049009a217c2c08062830f29545108a45116627d2053c9f9144a291c4598a5a80c701648e9403f830e16040c3808d007e029c306860f0bd213ac1ba923b04b6004417285530e521cbc12582a51402018c32042e589d6092c1528a0101f10a9647388cb11f6272c46c418784b600fc04681870e46163c125c66108c61a3477f808512ea50720c3c03f04b618fc1258187011a029c275923b054a03e40248019009a016478e885f01423b3c02d804928d20f8c41f800f00c10a961258187007e029c30684eb06ea198407385950afa0a9424d928f0402474c154c1552a7e153a152c60723ee2e2c1fe81550a9d092e04684eb04b60dcc33084eb06ea220c12d824b09ba204a125c08d0b1d061e01f80a70c1a154c397854d011a061c0318eff0b1d061e046854d24fe163a046c4eb014e183c01f868b2d2a03a4046830900b61c7c40785870c1a17a41ba825b2e423c744fd8ecf0b4a0f6c3fb883f05ae13ba046c71f101e1a2cb4a803f01d20bbc1d6825b0cc202142c1857f0b0e029c30686070bd213ac1ba923b03e616542cc8ec1011a09dc1e686df0dee028476782a512ea0f6c24b845b0702059c0c386ab2c72348c64f8ddb0f9233820c3c18705520f1c125874305ca32a45e889571bfd0b9617285770b550f1e558883d10824a343d888932346144c54442a9878e0aa46f943c79e0a58e2154c3cb194e255c6fa41878552061c57283a11a75061e0c38ab08553350c1d08ae6830f20f494688931a9e0e84575408d81d2261201fc0a70c0e13ac1ba923b1276158c377849f007e165427580f924fe311404688d31172239c46f88cb11f60f1c1d7408d89d6011c521804904c249fc236869b0d4a163c78e851b0c7100fe2758375014e127c12686ef0c0e24ec30685e90672198491d846d04b61a6c38f868b0b0e203c2bf8583011a16542158a43007e03e41ed8049003e006c02d8c451e3a098428186f528d213bc0c382a91016110421f8257256913be1d788b911ce1f2445a449fa476284c24f871f24b6100224fc68f2d2a1bbc0538607127613ac330923b08da096c34d86130b2a03e40248047003e006c0258c4504c2290ca818645093e0bb422d83ad141218c40c382a90d4a13bc28d858e8ddf) (ReplayFast.packedGroup 6 0x226084807d20f6475481a80452276002c89b850f03c22a0203ed12b0212475481a8045001603d403e88791d92146c1ad81771976445c4cb8165226e209442a9133225e464c2ef921080fb40d40a480452276002c3cf879d0f2a1ecc9ee8a590a1e44d42cb913680cf0cbc08491d5206a44ec033850f226e059428b89b680cf042400591d5206a077c83d8149008a4f743ca87b514b244d4aad8fdb019a07ea022c1a32275002e0f98ef9035a01143f88979001618fc40e8c6c80ab4f840159556801704240f9804512f241ec3f8955b226a03040d68089046e0d141058ef71de6078c7be8d9b249603cc07f903500aa0974033913d117a1e6403e846d08e644bca6a800a80ab07cc02287f112f241ec02a8d9b01fe40d40d6957902fa078c7be81090496556c89a80c1011208dc020820b23f21e64003832f072e0cdc430910708da09c411887570af501560f18f7d021206b40f980450fe225e4125907b2ab644d40608089046e0104105913b08ea574481a809d23f201543cc84a7000e55641978176813b44ec022834503e625e4084825d20f606b410587f1011208dc0f195d1206a03d47be955b226a11d40608ef71de6019c03e87991179002e12e913d04a23df48838329066e094c00591170b660b7c123943280cf097489e903501ea3df477b8ef300ce04543cc807d08da11cc13d912f220e0ca422884190b66002a03ec7890ffa027426984d901360a6433c807d10b909ee2368473277e44ba12ec25f04b20974883406784a240d419b910700ce44f412c825d942a445a033d035066e441c19787352d4a171c4928067277d078e02281f303c625e2125cef9005e090e31f8f7c818310fc2198439226e44cc89784c50a5218ba022c1ad048644dc125851b0a7244cc9bb90350062070421a804504160304a8a41c181b6034c06691351efa51fc7ed40c18486092c29d80c1224a0704132825d227a171439d40c181824a22125c0c1035a04f20d9c43b086a44bc89983f9279904260f98a388183090c0d6820b03e600a401080f301fa04143b490ad036206cc7ed912b046e030426384bf098a44d489980450212515c09d9035226e3be40388069017e0b7c16e81c1299e210cb524109a26e10fc25380fd206a03cc0148ef90a3614eca2d86472d4a1aa43838eee8183041485681b11fb607cc07e8769206a042408380f3004200a41219137035a3be4060806d00d2039489a843f0276146c29d945b2d4a1f3c20a4243835a22aa11bc0c901b6030425f91348417050c0a4907b26ee40d20f1c1ad1df218fa0c3c1871bfa15c471541878ad64a7a028c0510b3644d2028c07102aa41ec0b1913702b640d40b0813f1fb6037421f805122661b3c28e8a6714a21654a7f913b08da061a028d137206a014428796a5227612549e34051a24a41ec028879b106a152a0e3c0f527ca0cd4b5041bf83a246fa0dec14101ea250408b82510f3628cc41a92cd225d061e2878216826b13cca3e4023826a0e6c011801f007e061c38f868b101e160c0de84f328fa14141cf8c0c837b1a2c2b38751037a0f542828cd318f211946d28803038d06f612d93730b960f6c5248616830f141466f41358736005c2c38ada818b214441d881b15fe0cdc4ad40a58d161c7c88085970a0d008e516802307360e2c66440398e3a128a011c71f101e0f542c18587003e00fc011878d083600e427c839b18f633945c78cbd19ae117434380af0e3a04b425888eb0a45008e0118039873633da011c4f9073631ec3718ce519fa2e3c65e8687083a04b4146401f8a9a007c39e80230b02166c0b095a90d85008e2a6801f0e46176436e8e510bda00e42c0857d00461534391801f0bb21b74728873d0e121bdc2c5857f007e13c427996230b26029432c80c50ad61414929922f10c6348a062c6592d9618ac2b8963922ba0c148f5824307c502962a6801f0bb200e42c0857d00461c24305858b014a2f8c7158e031a86379c680937d11320d744268cb51b7251ac63140a5803e176401c80230e12182c2c5869b037a0f040528e07026a3522052c58109e615f400f803f0a9a1c8c2c5860b0e7a176436e8709004600e426596230b2606f4052946b018a15fc1f183c10a36096c34d81e3030e011420d95270dae0ce40ab82911a9a145c12881bf108e3ad40a781f92a29078e6ef8d29026b159417b40a5846e029409a41bd803e176401c85810e12182c01f8bbb174214cc5ea40a58782061c052938c826b06f462340a582ae46bc09a8d4d0042029427482db15de12ec59841bd99d238dc6ef418788be1a0c2568809101a494444c885126fa34c201cc5810afa008c2a68723003e176436e8e510e121b7c305858b0afe00dc2d284cb007238cc7098e3b1be21594105403980720e6c67a4039945a0d0ca35944506d1008e00f85d90e12182c2bf803f004600e46ea40238a9a1c8c00f85d90dba394438486f70dbe1cf4305858b0afe00fc12d81870afa008c361970709e213cc01b8581037a14fc23281e307c6031420541e3ae0e1b0c347946b03c647ac125874104f6288c9da82db172d09ee69b8c6914da060c54c424b8a56009401580c11c3d078e135824305ce14ac0128468837b055c14881e3026a3534a7885e1004206f4060838307c6260c1734023830e1534391801f0bb21b74728873d0c16)) (q (ReplayFast.packedGroup 6 0x44940288f7d001a44ec287879b106a101c89e87990f82000483d815501ce01cc03c8455137609b41288273222e441c0218335043e52dc10d85b3225e0a5c247956a80f3000483d8155001a44ec3cd8835226a10fc0ea86d500ef146c09d4073a24a01447be800120f63be42cd91350dca0372028c00d2276143c3cd8835080e1e543da87990f12014403980d30b36435a039d13d08aa003489d81a7000241ec03390d71376000c13990ad220e0a84a4f4067801607ea028c79b106a1e643c48541001a44ec000907b226a169421f847502aa1b543f280338a36292a006c033000241ec0248541012500160828083039605ea001c10503964d42000c003000200142c99134800b003400280030002311401b400d8006164400040058006435c06d80010ac6050c0058ef71de640d407a80051efa31b40fd91f30f661ed43dc8f2b0f3a270c3ca87f30ffa5224764800709f21c7418d96b30e061e043e68867103201447ed8047006e150428a843908e6295ca7c8ed50c6e1364006865114ba57ea028d51f12b253bc03c846f08ee499404c40058006000400280338b2244da002d0350006435c06d800b00023be42a0843f000a42b437680371fb6013489986cf1d0500162a0903501ea036c0059509030a1ecc3d091f31e56146c28e96a5011244ca001c5950b3644d477c800301ba035c0ec82428007166c03e913b0b3244dc0289035000a44d48568003226600cc033807300ee3df40ca807b01361e1c95f854880ef056c07381251c724e8c782407388da11d43b58f7c806710fc0a390ad01f6049c77c89a3035a29440198475048500ce21f8547105e270c8c784a7278a59147be8077032a026a001c59b00fa44ec2cc913700a240d40028033225e44d421f90ad01f6049c0398003134606b452884c52a2e59147be80770211000e22283f9226e10fc856806729f652ec212846d1fb62944253800280e7166c03e913b0b3244dc0289035000a00cc8979135087e051c85687870f064afc795854700ce0222019d135087e051c85680fb024e142c29e89a30a8e00341fb8a51105e44cca8b89c31efa035c0ca94dc800b44d421f8147215a146c28e913300663df406b819500f611d404d87830f163cac40b808909a6136489784a70a161f4400283f52af644f2019c51d226642b409380e72a2e3f6c06e8a51006611b423894fb225d00ce28e91330a3610fc0a3815b0082000c253862f225e142c0398991227a00cc88380c104ca449419f9490818301040a380350d9101ce0398251084a0fd45064051a276030403e90ad227606440a080fb0b3644d408b87930f323cac3c48599226e10fca2d851b0a3a44cc044912f08e21f947be80e72a2e037402881bc811352e43178fdb01ba129ca68407d80fa55d481a407d8b2a44ec2cd913501123f6c06f814101ea01f2044c0df0b3644d477c80e1039a2294a988f7d094e0bac06b9035028203d407591330866022423a81a709a61e5c08b40eb898a54c206fd575206a165489d80c18a1e02ce2cc91368113165489d407d80fa3df402881be80fb069c191952080a753fc7be4001a1ae00042cb807d226e44bc0298088800300042d2407da1ae050c022800b2276165c89b850b087601f47ed80cd03f61edc95f92cc80fb165c89b90d71df2556c25f90ad00fa3bec7be851b0a3a52548999563088e1a548f094e70c4e5322000d0d7013a435c00581432276011489a80db1df2059c374812f00023df42ab855501823f6c059863e8183036c3d0812f0e3a146c07d800b028629643da87f30f661ea479585411dee3bcc8a1807f0fea5344899851f02e21a1c14084a7089218bc212882710460c7c89783f510b621cc23884390b6e1022059c127008e037c0f7912b0e660d6c88b826b134d000686b8143227601142cb913514b21ecc3d490ad01b61ba47be87b9008205cc0008fdb008e037c06091f904a2269a033d13b226e142c897815320f603ac89b913b0a3615f42c08053226a169421f80672aea44cc85680fb02621e7c3d189c301663f6cb2293c500ee3df406b8109832a53da075c1ad01d64ddc83d40eb8016435caba81ad024e29442be8d332c89019e2cd9135087e14e483d851b227603ac033903481d7143c41040679df2056ca4885370e120d02029c5810afa146c2cd90d7008a019c02981b320f61e8404e40678b36435c005913b01d63df49e280671fb640d406694c081d7166c86b814f008a002c89d80d300fa11fc0fd90ad0f6a556c4e18fdb2a3e11b473f93292c45019e0228067278a42b47ed80cd0f42054c83d4089a27603ac7be848f00ce42b40449133086a147477d80c70ae21594b1193291c3103ae03e809d80ce42b203ed13b029e002c02280d303f61ed403e912f0f2a1ecc3ce93b3206a054c83d80fb0f42530c28d9133011312e4317407d8876142c495406780fa019c022800b2996165c83d9135028629643da8795000e55dc81a407d80fa079c1f2407d80fa41ec89b814f00ce0424022800b03e622a42d2955b1fb603340fd87b50f72270c3ca8007206a0574424910711da44f443580eb1efa0ca465b407da26e019c084804500163be40ef96ed2256146c03e870913ee14d48998435114e44dc022800b03ba3f6c066842880fb078453b4067865e0424033807d20f60414044854d2cc5) (ReplayFast.packedGroup 6 0x24341008f2e806700cc06b80dd00b20134024805f0b2e15f436b92ed09e900ce02d8059006608042c9803301ae016c00d801902f604240508120821304240198019000e006c0bd859309d25264088c4db0b1d00ce06b8033000e005caeb85be8213037406b805900be160c91d84f481af003c08880d7124e042407e81152606160c07541158222035c07e800f02122404019804b008e0af408a40fd801e249c326805b00b2017402f857f0afa24a448c890f01fa494a084c00f01ae249c088805b00b2017402f891901fa04242bf857d12525c0c4874109801e035c4938019000e006c019804700960b8c177817b01fa24642cb8593122a045408480c102da242a08ac00f00b6017402c805f01ae24a448a87150222249c32684cb01b5044600780dd000e1bc4491410b92661cfa019c0331e3a079c019c59b0066003c00380d70742249a06bc6f1000d00ce019800701ae312c02d801b0142047c08540a1801e0374491800700b2006402e849301420c5c47e82fb0341035e02d801b0242035a085c00700324f5450140d7800e280c16b8491293100ce06e800700b2006402e8033002e0f4c69783150142035c2c981a0806700cc1d6800f00b6016402e805f1252003c06e89230cee132c00396bb1132212c91488fd107e24141d39369124d00ce00780dd07ae030449180331201003e0858019003606b40bd800e821f25a43e7410b80b60164a884109809a012486190bd0a3a417a082c7f723cd03f6003856f1231037600383a101b903ae00389071242245448789010bde246206fc3d707210376003805b00b20374352820081bb037478e86a5000d037655f8007001e1a9449340db8cee1a9a06bc92f12a20bc44b740d3a4a22ac2065c2c107c503061ea80c08017051400540c18ffe0f9c3e140bda2aa12ac8a840b39132590a00ec68f0cd5001e00388f51576001c47a80590032007402e88ad014246d41198abf062e0ca2007c049008e34da003c05b00b2006c00c80470092017405988ef017a22a4100839b116a001c0078179267622b418b82fb1059001e00380bd07be02f478e80b311de02f4454839b116a016402d8201008e012402e883f115a0c5c17d894a817b02cc00388ef11f602f41d783bf11be19dcb5888d2817b03040b3838b117e237c05988ef000e23ec02580bd119611841d1858111b103061c588bf016623bc1cd88b5107e582405dc30f010a0002059c04d0166237c00388fb0cfa02ec465927f118a15f471f88d88177001c47d9255007e2312059c78d11cd001e003838b117d00ce34d805900ba0aec17c8032800f160c465871f008e1b6c2c388a9015e001a04ec6c101371c7c9ce40998e3e4ce2016c10b005a05e2039c0af00e5024e1c4865b17f102261788aa4810b0be41d7407d88c619bc243407b8cde121c145828680f32b9c2b58ade80ef237403b8113160501de089839b07162b1a039d26b10ea19e422e84cd095d019e53593f10e6d014e2ca865e801b1994385874b24764ca4006832b0822462cad4891a80a30f0468d4045a1ca366485b4043810a02ea017c30f0001001e02d805f00ba0164003972100863f7c00d8045274600bc47a838b117e20fc99d8bf11f9a0fbc00082a7125900be017804500b6017c02e8059000e5c840218fdf0336063c7e68fbf17e24cec0c0404580b60174021836f1fbd001e79980431fbe016c02e92a5000e00be6228f9c800f010c7ef804b1faa01247d780590282011400387990f3620d445c835b1fca00bc0ed91d2805f00bc0218fdf009a3fac0258fd500923ebc06582b31fea1cd42a48ff0808b069c0cc8ff30b2a3f32021c04b1faa01247d786cb008601146228f9d02661e943ee810e809f0fac0004045808a0142021c043009e01461998f9c809f010c022c32f009d010e0248faf00963f5402180450fb6043a022c04d1fd63fb402580490d96228c7d7851d1fe23f5412b8145120616647e6404380923ebc0268feb0a3a165c7f84033862a0002005c25706ae3582001c04326310006000907b0006002c89b814f21ae052c01990348017000c000907b1df2166486b814d0292449481a80fd0016000c2cc90d7000241ec0a4903501fa04fc09c400b8a5e149c3624003801a014486b809d000644dc2cb800d00a2435c022800b000644dc89d800120f644d406d86e914b214b47be87b30f6a1ee479587f30ffa014c253806703da07ac8958fdb0d9e1feca75862f05760b0c01583f5225e445c23884210872102412484d90be644f2033c4a702b204dc9e2802929d61b3a029c00d00a2435c022800b227644d452c87b31e561ba47be80db000241ec77c93b71fb607ac31f4051800602ca019c1d526ed000e000907b0006054c81a40038a82003489d800120f60444287800302ae014486b85a5033a002c0e081b323e6530407b803280a3000483d800302ae003489d859b03aa44d421f8051215a01dca5f40518b3644d4000907b03aa000c006913b0a1e25f4029857d00e5000e006913b00a24ecc856800300cd01cea9880dc80070004001907a80a7000483d8e890a36072c0aa8105001a44ec2cd95230afa44d4a9886cf231e11b423a805280cf003489d850f02221504000907b21ae16940ce81c10366019cab387b680a30444006800120f61e543da805121ae06740e0806680a3)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0411a400d801a39dc062400d804e026c006803d072e33ba006c19d0206009c34d923b0342395c00b81c10019040e6298187004f46d404d80271c11026e081809b18a60e745994187872e33d204dc1870135031634d81be81371a6c91d85830fae1b0401b809b0133026465d80c4830f575c1eb8b4a82eb0a3c0ba83d30d2a091400c8486820716cc34d819d0e961c1491d81a1004e040c0c381c188be19dc17d8a9d0ada005c5b383c1039a05ac16441878d3600048c595bf1cae005cad48466804f48ec33b875d0d3606742548b4b1292575c3868caf18be0c3c01383ad039e158c0b3803710da1534a5e830118d62c9a072c16b1a8103160bb946909ea05842d240398b0600e2033c14900e204ca01cc6970e3e551c3b68067059a15fc3a681cb03ba00e438389530bf6179430183d905be1cdc24685991a6d00e60e581dd01ca1bdc38480c50072169c36886151b3a061c6b6945f1b1d039638f846d234e03942cc85950b3616f423c810d81ce474a072c71f08da469c3a683d90c06054c0e084790b2e39642de84f5252605dc072810d1a6d07069e281c11a6d07765d68bb50a0a2ea2086c10d0f8e0cec157867083971c143eb81530eb1019e0e580670afe360c2828d768397072c033857f1b15072e0e580670ba215fc3eb871f02a658fc9948d89044e027439b96af0b49072e383870900ce15fc062ccc71aee36140628d8280cf16a438f954700ce1bdc38487050073447c0e592f51a262eb418e8cc9033213e401c41cb9a322ed466783491b29019e0e5851b0e3e1744033874d07b21074843871903ba2eb40c0856d13ca45f42a08595006d077620e87190e3e04b468982050bd21cdc68785410aca27920e5c71f0e9a146c1ec81cb1ad62e9c0be8af502d641820e9c8410f6227420e5cba7025a3432049c69b05f600ba046c08d0126160404640938b7e0eba046c08d192e072c1f0809319125b240e9808d192e48ec6438c8b03ba324cb5d84cd0c9e22648aa884b0b26165caf5932904fe32420eed23b190e023464b801f191a1e3c64741d3992a0e841d74093811a325c2be8c8d0396323c645808d192e310c64a923b190e1e3c23d867d156e324a046c08d0b063222046cc8f0e3e024c052808d1922321c64586730e12031463b40939916323c049888524d2074c64a923b10a2321a0e9c9c5191d024e64784fb1926074c63b8093192a19342b394148127323c91d93a3190e0ebc266809283a7324c3608c8f08c21c0c1cd8c9524761f5c04c8c87006e17a42b284cd265207a464841cd93fe565a0e5c7bd16ed07063639646816f1a6405b41bf844600ba0dec3bd08a506860d08c31073a2c220d0d6c7157636fa0b7c1a1037a36fc0b78d59070e2aec618416f8d3639dc55d816f005d06f638f81a10afe089c34d85830716356492d8c9b05f2000498693f301da06ce0a985a48343068455f8dbc83435b1c6df419d814e35e455d8387189906660538d7907122ca2053c0a7165104fe41c813f2e0d029e0ce81992746029c6548199157e380417c802e814f029c73b8e04814f2ca40538bd12b66005a053cd2b035a2ca40d98e012b0607d41ce959b189a2264053884b1b760674327883f0e1e059c6fe952f1be605a404881a10cda06620d9cb29157e06620d0c5b111161a546ec8dff0bd657aa0cec39919d9029e91d80a683330e8470141858c7618cc07285c0830306745458199151a06044429191005a0614547419d805a2a3c0d083af03322a340c08885232206720d0ca8503322a340c0888524d2068453f89c51501068654281a10afa2a0a0d0c199151a0604442919124d200b4547871525d629f42318763106217320cec76114f1066655d8a73173206649d18a72833300b41c38a7b09520f8caeb4185ab3629e20c0c1811502159c54241818ea20e7c99f8ba314e62a1c387806082ff023c47141798032189a0b9c2f9000100b60b9802d151505ce5408173151a1d7438f80a5011a2a140118a87062229f20b9c02d151648ec5408a8514fa0f248da8a86805b2a04016858314fd00b60b98a8d0c9a00b20b9c57f044e2a1491d871f0fae1c1453e80370ce64ca4543402d92ca2a12003c007005901ee003807a80a7001c02940f9800e03e20b8c00704ed05b600383f082d3001c0b44159800e0a6a01bc007006d054e003865e829b001c15b4149800e0f3209fc007059504de0038a008267001c7264131800e2ffa097c007183d049600382fe822f001c4884115800e137a084c00724f503f600383e881d7001c16a40dd800e074a06bc0071399030600389c08143001c4de4075800e05fa02fc007298d017600382b880b7001c4d84059800e26b2026c007134d012e003897a8093001c4d24047800e2652019c0070ef9006e003899a8033001c4cc400f80ea001e003800f0032005c3788c4b03ce575a00ccf1d001f0064019800f01ba001c02d8059009a012c023805d00be006c02489231142245449493030b06248448c890f0506107448580c101d624044838927047a4da48908315125e313a024c049000d006e003801b0093005c3788caf1895006e0078913001e246406e89230cee006448a800700363b34486401b801e006448a89192d7a48ec49340198066003c06e800700b6016400d80190b02248c2be890f01fa05ec622923b0146) (ReplayFast.packedGroup 6 0x160c0ac8ac9159615e4111cad9159a232456841f3959a2afc56c875d0045048e91d8ad8816b2c4c0ac8b58812f1c7c26740958bce55ec2f140898cc628bc662858e801b2684006407180de01c4044400d88da00340f9870d012a02d440a40958e1a565409182d68113236c0af400d801a15b42b98198801b022404a90fd001a1c34207400da1fa0224111870d002e025c23693292b5a106401e91c30019088e386891c811311b45e290fc810b0c3c00083af010a022210fd4352c461b0a0fdc6df1959071e0b081fa80cf1c240334145828a071a10dc75d0ba908663a689f284234e8c10c40df832621da047c58d01bd010e047804280f71bac03d420b802e144a102d14d22ae420481d91490a22030a0fdc1631abd07be89f83312219078682883332289077e1a98a1c831f42dc0c7903c834b3e040d2903c8327064ca6481df1a12078431f89350e9a3aac7818413078230520f0c19303be53246848c4a83bf064c0f791cd0c7d064e0c990c4830b13043128185096d064e0c98f92831b3ddc0c69030802700ac0094183896e525203ac45700e905fe0bb820082831a3c16886bc824b1394363409f828200c402084351415003e09282850cde390c158809f0456003a0bcc74d0e124cec0bf883e82b3060c0ac817503be072c0bc846d112a49443b7962505b64b245a341df839605e45989255165105660e5815902f2193c5ae8b33247a58940f08571073e2d4444685e9155220143938a1082330464096841d135d060e0e5818303bd0786327861b2c49077e0e581df0e3e2cc43a6817902b211b436082db0cf2193c236869b23065a4433396390806588caa18707100e1cdc437945083bf05e438f8587030201cc1c583af0db600e20e0c7d703bd06f62ce81c082f305e45918705037a1d620efc6c1006d06f60bc8b230fae054a0c1c46d0af505e60ac8b1b08622c940bc857f163105e697592f5107a1bf437c880515962c74aa484031a4e13220acc4cb099a05643a88179164a161c2bf8b1b044e15ac07c85950996089c07c8b1903022b846f496b882f313340ac8175112a1dbcb128b1682b313342658b2302b205e459241598fae1b0458d81590b4905e62668b2300b22aec54d4093910a1dbc8c8809282eb566c02c8a9502ea2b741c5838515de4e8c562417580b2566c54a809324a24e841d7818315c234e40c083d315ce4cec6c884610fde2b1436685610ac60e6c0b392f715dd024eacd805910ce024c54a8175075e58643268abb15dd05d6acd8179040a016454a82890126219c404867724ea1c4c57581750cee0f4c2c48ae715c2118425684af083602aca1f82e90bd214320c1c1bd0cee565c2c481808127024c0bcd59b0c6a5aea049c0930cee05d6acb81808127566c33b923f15ca566c43380931b2207ea049c0592b362a543a786770e221c4c575858915c2499c26683bf15be0ebc55d866f15de19340ba4059873e01640498b3d03be1d740bc84a9072e2b3a049c2970306024a0a1d50f029e050c93c418383c2082c0f0828f030606041e98b4706fe059c1d184611809082e14b875d247612a45d98e570a122dea0f0c183030219dc0f08899109648a41c38b0324762bcc266858515e907b614b809283c301640ded59b0409060e02c8183037a0e7c59e41bd873e0f0433b96e703da0e1c096839711361ebc44b92970faa194417d871501b6060c0d681e10bd21d7456c8b03064e135c0b3863d07da0d8430482390da6148c7e181bd1e2a2c8a0f6c183042106f61b0839f0ba62d520c1d1b5052e024c1c3839703060c9c0f085e9052e1d740de84a928e906f63a587210d2a568c8f4834c83070f0402c81e10bd219dc5678ad30e2a5b9c2f5889715aa1f5494b872103060ebc34a92ff158a568c20d812d0472148c369836283070f0433b8059159e5b9c44c865105f609f40c181bd0d262b2a02cc1e10bd201641cf860b0afa2c8a02cc059075e060c2c08180830734e48fe93ac80b307b40c08d39112a082c92881e10bd20a5c391860b073e060c384832500b22cc46b78b4684230e7c57741ed83da082e0f085e9052e182c20041ed87a6562414b81e10bd2182c0c141e18ca20bec14b898b070e21a443388650ff249448c8959b03c207b456e8ae71b221fbc23086cd0e26158c2b0839f15d6059c57786951176233456293a515d107b632882fb131621948c8959b03da0f040c081fb040b596457241fb8b122b820f6c65105f6262c43291912d75078632882fb131621948c893a1075d07760f081ed167e2be43eb81dd1676054cb4441dd8fae089c01b875b0cda07720f6c1df16762afc0f041df95f207b40ef80c7167a0e4c54f41ed95f20e1456741e98b0e00b20f1c03701e216920bccabb01262a7a063c1e326760eb406388990c59031e425884d03c61c3c59b864b26760eb433b8ae503d24e8c59e86f92cc205e416386a32a8216e4177821308e2470406341798e1e2cdc37c883f02ce1d3c38485eb16721a5439082110dea1b1c27b8179018e099c59a41e983c60a2499d83250eba2aca0f1c1df03c32af459e41df95f24e8c0eec387153d073616995a28383168401b41bf86060a14b25419da6c2524407c41878bd2182a081c17723a503166578016801b003455f8abb165e0e74628409ba37256a2006cabb0019009e14494ad2b06)) (q (ReplayFast.packedGroup 6 0x24da06bc06f0e9e020435986ad0c0e08cc9c785af2805028605085970c1e020206ac27909a9033e13a8656819318fc69b40c3a6ea042469340a9a07a0cdc886404b85c6012a022c1b9008900eeb1c84990075028e9bb82d6813f150404040959352082a035c16100d5020600e873c80db06540c88f468057005c10095ad2a3a017c035809f25c6020400b87d70146160c38f80ef2b5a16f439e870700a60094b898691005615fc04a85dd266100ae0159579082a126403640958b7a1c1c39e87d70b061c7c07795ad00a60094b898691012a179c4ae924b093a01b2051ce770225027e00b95ad2a3a017cad4809f2d460484080801709ae044c108847c813f005cad6951d00be022e029869c811321f40ef8b748103167c34e406d85b61032035c01702fd01963bd8000809b4e3c605404b90fa0eba01acb3b1c2e15bc712401b84ea0c1c01a801b009901065ae8b032a522bba014c1712c7100962ca801f003a5a2439e85e90c1a17f43078137004a00a41d08988805300fc00e859500521cec3849689033a3a6c0319638804b165400e80290e761c2439e860d0c1e04dc00f858f00821d74b44819d007e3a6c2fe93f10c0e096c03181811852198c76780890432038c012802304622cf2012c02502dd010600e873d0c1a183c09b801f1bd10096012926d11f100ee23c81a08053007439e860d0c1e04dc00f871f0b1d00968c08837211245cc0619048803b00d40b0825b003e0094270868d0b0600a4036806b01da07fc07086c3131a17f4398872b2a02014c96b924b041e00741f18132805305842c28200804b014c01a802900c6096c01f801f004a01ac27980ed01ce07fc07086c3089a17f401d820f13d64e0420681f2807703b468b86c30e621cac8d385fd27e20384073825b003a010401d804b05ca0a742c7404b9996037c4e98f0b0956327c64c8405194500ee22680e101ce03b4064834705ca40cc01d818d214d010622680e101da03240c083af068e0b94723803b20e63f4c0dd90a68077095415f8fef1fd23e6c04f8fac804b00d40b0825b007e007c06b803b0152028c3478689004a10b42cd86c300661cb422c8057082d00ee01a816104020754014803502c2035c10085872d12007c008803b04ea012c0ec81db008228ac2a2404180c6010401a816104ea02845388033085e00a40328297045632ec197933b072a40ec7f1915322b6446c8ab8f7f0296034412c877880cb00ccaea955d05d900ee01a816101ae5a2400f820100221b0c27880a1026209c450b8c28806b00a4031825b007e007c0d984f309e2138401b9689006a17f430787310e561acc35686b927e200ec05480652ab61b1c2d78601036e09341a383af002214643b38c010a3a2df2032c1b309e600d4356803f04b602a4278803700521ae4b44813109d230a4303860f055e0194b244035836613cc27880372d1204c4270802900c600fc00f803504ea08342a286b70d6200ec7e2842b01e258ec040808b0022161c0f38205019e51ac9a38394819f46e498a8dc2811706cc279803f04b613840be8ab91469020601481b309e613c40988037006a09d401d8fc50d620204031825b007e21ec04580a909d20602045c1b309e213cc01a8275007604c47e280810b0e07c4045830d10b20f72045c13106060f4c225408183661adc35880372d12138412d955b01c6022c18195991b8500d60d980370052007c040955b006a07aca2b403580c6064cb839677006a06cc12d803f04c2414406790f921aa43ec836826301ea2154876821f023e197406a81410305033e031918700c600fc86280f72926033c846913922de0364a7d87a10a3a45ea067c443019e41e4555912d0f4e53ec28e9130819f098c06c811f22e10206b838029006e00d404080ce806b018c01f8031006a0ce482094fb0f1902060d984f309e200dcb44802900c6007cb76945702ae02040088587132e04e49378347020e0e0c1ca903b1fc6438485a915702961fd2067c03700c6462401b8063019e098c12f8259220a172488940cf80c600dc0208261036600fc00f869b019e250c08f815d2ac617442fa8443087a45aa020c04114a5057601b894304c2276463391872c724aa208fc69b29f6087c4ec85b3086e17da067c26121f2293c86a8fcb0886033ca8a92a91a3e53ec7244029805206cc27984f1026251e2014c15d04b600fc00f94790c3a47b408f836b2862396401480a1082e1b0c01995a908b21614216414f829e4ada025c20d0e8209ac390804b009a019c637420d8f1a1d0412d801f09e21384212820d07fe1922118c3af16462d545898b4f015e10742028fe682e3143c8214133ad1204cc0b881350c660dfc20040f180ae09c4314825b29da141c07884f1054619240988811138d02f605e8fe484571a3ca35813501ad04be2a98551025e165c6624223957e00fc2bd41f391860602091c5eb11a9024e0f9812315a2024c565822315ae19344b28acc844700fc0f9c0931592056456b822301262b240ac8ad715a22b2c23081f315b61a0c92a932d1e022b62111c01f159d024e02981f315b6088c56b809315b2016455d8a9281272b442d680930ace2b32049c22315ae07cc56d80932cd5088eb448ad915a200fc4f4801f159239a497a8ace83e708ac0f98ad70b0605645648acb25b2088a115c1f315ae) (ReplayFast.packedGroup 6 0x32c20f6c1cb179507ae0e58b8483cf072c5d041e18396362a0edc1cb199d07660e58b4683af072c55341d583962bba0e3c1cb167907160e58b028383072c59841bb83962d520dcc1cb1645069e0e58b128343072c5ac419d839623ca0c9c1cb17c506360e58bd4830f072c5fa418583962d720c1c1cb190505fe0e58d5482f3072c5da417183962fba0b7c1cb17e505b60e58ca482bb072c7124157839635420a8c1cb1bdd052e0e58cb8828f072c72041418396369a09cc1cb1c6504de0e58e30826b072c71e41338396330a097c1cb1725048e0e58cfa8243072c680411f83962f0a08dc1cb1a4104160e58cdc81f7072c6b140f383962dc2077c1cb17d1038e0e58d0481a3072c5a740cd83963672053c1cb1a6101fe0e58e0680db072c6fc4051839633ca018c1cb0af500a60e5809311ba30a4684823e802b3f9406891548017072c650856f194900269788dd30b49001e0c9887a800b072c2be816d0b02014403680090162166c2cc8007000a005434e4007816254c4abc817d130e146c003908f230e28c47f9918306f2034421f807f010654b411094ff17e205ec0f090510cde451407980310016448c8f180a7005247ec24b40a7828e151c9688a2880ff55d434e4007aa6215b42b481a9000e55d44b34007a49655e40be89870a36020ca96822101ce001c9a3904f209640047ce8ac302a210fc10b80d12072151c82388330a621ff49f284d9205e25341538de080130e8400481cb1ac900260e5816d00da15f41d08de70b0201440be8009064a261c384853103ea059c2bf8e33078234e444d87af038a01fc1ce8c63014e02c660c89f0814f072c2c0817d064a261c38485252af256b4a8e872302d21cec02482db0122020c077407f815645f446784ab0b36460a036c1cb0b0201440be857f0afa01b45f18be5178e1a0c03f801f17c2029c32686fb0ea622148c8875f0e2e2e6a03fc1cb0b021b62036c58100a205f44c38167020a15fc2be85810ade22440369243059e4a1c3b8888f074e0ea499f80b100fe007c5c8407f8e120c94298807e8163160400f8be680ff1c3c5b685f916dd01b62b78bcd08c215743b8888f074e0ea499f8b9516e61c3c5f54051839601b42c086d9039601b4028816d211e046c0e5851b0b0201b40b68051211e431407d81931fe601fc2bf90fd019a52243d1879101620aec1f1915d077e038a08dd0c501f6146c2cd8599230626d48c3406d839601440b6806d0213064c461406d80a215f42c081090236047cb82806d02b60654b878f32823f5c14036815b2e1e3efa08dc1ab02273d340dd8f5e8213072c0b693c51a6e3b0448b4107a00206ec7ce406d80da40440d38f5e80a3072c2c0816d014615fc0aa95ad2a3a00ac02f800900a24ddc1ef8604820b072c2c08be30afa2f2c2bf8bf517aa0b143b8889b1b221c5c5d04101952a072c1d08c20810f1a3c3308a1309d65a54b5b849b060e021a07cc1cb080103de0e580170126237411f40f5830a0b82078c26f27b503be53782af00f60cea028c1d714be0ecc02840e3877a2e1a06fc31f047a1a0490d40db8e26048a062c2bb03d900a601496391d0e45b205dc69b0175027638a80da81334c4c0c940738fc246b4b734067863e0f0c27e86230fc213f4b2f4043aaf24c8a01cc6990085003601c8d471a7a2ba401f800c807300e46a580670b063492033c0391a961a6c25380530d82019c91d809d0e1a0262033c0391a96019c5ce80c50e4a1a446a4838b1a2a39dc64081ed073601cc01e8cbf1a3a19bc0bc40c58072352c2c380531a5a2e7457481f5018a1a6c87e859b2a3a56b40e395a90c222efa062c5730aea347491d8d4880cf2ba400b870901de4bb4033403981c62ba401c8d4901be1bec6964039807203c45ce40398072219457480c50cee03bc9d1803d030e491a071ccbf15d2005c5ce80f1074e352206fc0df0072221206fc0df2cd50316008923b00cf003469e40399a7a464433b9597173a5aec1da8d15077e320493480671a4a11846c886cd0ac2059cb04803880cf4644b2c8d350cee565c2c48b9c8073005c574400d9a3a03146a386a5173a038c072839d1a96210401e871f0b061a2c3d88135025e3494029887f00ce00346408cbf1a9239dc1c78038818b0314077c3a11a910316062800d0382352a062d23b1a3a03c45ce80c501dd03c607180f11a8d031691d8d1d0ac62ba469680c5107a212c35280171a8e4e8c284803d1a6a061c72740c589f6157caf9855b02ce34540628b9c81e348ec68e83c11a7a0ad469640ef801a2ba2071c01f00c600fc69a8d1d1a7a13f497487711136038c6a4838d06423512071c01f1a6a00fc68e80631a7a13f447b92e881bf15bc69e40d99ffe06d47cd401b8142006c19286c30e9e036439487350209006e00d832501421d3c06f83810c7629c428382090c3a0bca06fc01b14ea0284abb80f880370c9400d961d0d16479c06780a101be0c340988663264d037e00d868b064a037c06780e323de028428391c707ae0c2cac1823281c70de414e40df864a471c05080df0701006e19291c70142006c071838080370c948e380a1003647bc071c63b01bf141c104401b864a479c1bc82f500a6006c1f140d9814206ca06bc4b52a9d0286050836d12aa046c19282f30b2e035c04080a106da255408d874f0d5a))) (q (q (ReplayFast.packedGroup 6 0x7dc0fc83ed008e0e841c5839b01260c9c0d6875d09ae059c1e086f90ca616cc3a7839f0e2a221c8ff8899112e00d442687d5252e4d1c02e83e305760194573807909fa3714033c7ad15c10196096835f06c21b4c2918521086a09043df82592a81017e0fb8129038501763dd88e0808f0e8400740198a02006403d40418c9a192c06840338b4e16a406885db0375003e02f804b008e00fc0d0805d030a08fc33b8709001e07742a687230bb21cec13c81d506ca0db4060831f0c1206cc0938581030205f41ef8a6314d1003e02f8047007e068402e818502ea225c3ea88990f96012c11f8709076a146c38a81d5001e0ebc1ee82f9008202e41e78f070002059c06f8239015608549f481bb0e42251453481df030200cc0f8400f80be012c023803f00ba08fc0d0818501f205d444c928d0e120ed4032806701a201cc0dc956d03761c848e587090e760db400740738f5a16141ef8f0680cf0fec9ba822f0bd206ec4e596eb037208e405b87ad0dc20522032c5510aa6003a02ec05f009615fc0ee81d50e3a160c0dc8009075a1c7c3a481e903b204b4230805780ce24f43f0404780be011c0c2858300ae02d2023c05f034e012c3ae805d03ba019405a81b9008e1c8411b81bb075e16a4044406580ba017c0d381d903ba012c1da805f08be13f403281a1008e018c39085591e1206ea032c1dd08be012c1da867700e616140c0405d80be007c2be80b480af1c7c023c03f0096019402f81a7047e1c2402b801d0e6a0dac2a885a3008e1b0a02bc057007e469c39d87390b3e168c307805d08f1019603284e10366154c07e80f880cb00fc02580650716069a032c057003e0774031804b00be06e422e80d10b4e195403283af011206142c381d9030205f4029944e8113117434183b52c86226444081d71d9e51ac26585e90bfa29840dd40658e920a0434383b100ca216c059818480af1c1c02b40658b0e076444f818080bf0e2c0254057807e096c31480570c0e44042278739156a2e7c19d404b84d2017c0a9808900962c143a6871f00ca161c031817d03020f6445b406580962c1438f8089038a017c0328b0102b2089c07d81b309da139c0a4839b0125012e044804b03b902260e28065003e2c0457d8af50afe2c14b81856715ed017e02f80890b0e2c12044c05f03fa07fc07c80f70b32019457a868304d22b74a258899251a02248e582cd011a00740618b0115fa55b42c081dc811b019457a82690e761cf439185e911260772044c06515ea0524098814d0e421cf40ee8ee10599017e02995ad2a3a0194134859b0b320094580815901f203ec3378089160a1c7c2de804902c2017c55184a0811301942cc859b2b5a060457a8269038a1d7410d839b01260c9c56e83df1e0e02240ee814d0a62038405e40898a3604b446040658afa07742c18b050097080c0e240458e3e1b6a01bc2890cd208b490a9584806b2a840eb8567153900b638b812d23664d7c27e814f0a4500264fe8587053a00b400492990afe160c01b80ac805b002494c857f0b06014c0168065006a05440228b20806b02bc01a813516a615bc025406582960ebc022c56f02d6026451890c51d12049201ac0af008a00d459d804b81323fca022c119015900b60298009253215fc2c18b8302de2fb45e48bd9005a15bc04c915d1fe60b0c4af92c6806f092c5f040098b0e01142bf8227005a012c004803701622052004c5830afe089c0048045253200b4ae18065011a569499d8de9049e01ac044408d808a570c000802d0b0615fc94c82f9011a2df45c08b7f11fe0a0c5bc404b8096160c2bf82270012011401695c302fa03ac035933b00c903aeae1857f1d124a64abc824f011102c62c1857f044e00240229299016206cc07380eb1d12570cabc824f23a60222075c57f044e02c40d980e700a64a643a681a32b860bac8e9869f2a3a56b407586110e3e043a0d1c045030102c62cd804b0b36014c022802d180e065c0d190a4809715fc1138587006e0114058802c808b15fc11380530b0606b40049299037e01141898a310b360934ad295c32496093c43e842d009608ac00583b9017909362bf82270b0606b4004817d037d00260048dd3006d01962c38064809b2004026424b9c2e32cc6f281191c5901164b88044849315bc5bf41bf808a37a4534412581620112050c68f0cc60a147678485037d021e34782890e9e04943ba80a10902120c0434125849a2bc43a780a10f5a092c12440a192c60c0c347874f0eea198c12880930e1220fc05093e70fda0494532425187360612126c5fd14c9092e3a7824b0f5a2c945a4885324a206144e28b3284970c0c4b191bd2b0d0926181868f16ae1c6c592867f04924a44b3c94e527350926181868f0cc60a243a78239237a175cb2585e9090a299207dcaf3074203ea08cc23d0d020462123c0ed27e504e609c8b48848b1eb41f14139874204e204fc5e9013d00be108802e839701640eb40418396010204ac1cb0129090e0e58c28806b072c01a40b5839602d211fc1cb11b901de0e58076846f072c35d423583961bc2119c1cb0bfd01860e580608463072c245422b8396207a008c1cb0021087e0e5919e8433072cae94217839654e2108c1cb18e1083e0e582da841b072c478420b83963462104c1cb1a8508160e58cb48403072c5ed41f38396) (ReplayFast.packedGroup 6 0x1461f182d90399008e0308095030100362bf8587001a008c00c80aa80470d9411385bd0e0e1bdc0058019002601e4011807f00a201b42a180a680f3078406681db0a86082a011c02306ce1f8c0914023870a04ca006c019004601e4031803f06ca02b41b380a7042e003408d92c915fe20ec19a8228815b038c082805125664bf445940238eba066401180ab82420d9c1044011acfa0042005c69b0015015e34d805681532a440084025804a0042017c69b005d02961118010806f1a6c01b40a181420042031c0630021027e3528010803b0074008401b80360042040c081002101c634d8070807f00fc008401f803e0042011c0230021026e1ac801081333b3c0084097940e0042048c3550021023e41c8010811b258400840899a2e0042043c9e9002102162e4801080f71e340084079814a004203ac765002101ce3a0801080cf198c00840658d360c3a02ec303002101163618010801739dc005858300320174102805d02da0ebc3ae858700b6060c0fa822502d621043d8863d0afe07ca005c58300ba1d742c38e770afe0114115800b00ca092402d406580ca006410240658ade05ac23081f303a62ac2010c13b027a01a4010405d8576004436082f90002015e12381e327e5013e32580da804b00940d9404b8462090a01ac0350011004600c8011000a0682008c157009605bc00881a0809706b4027804b028d013e09b815d034205ac0fa89d123661eac30f80d28097160c38f815102ba02b40b7813700120eb409684fd08c2012c1ea814b034202bc0b581c880971d1c096871d00ae0502024c1c7025a075201ec2d3069e176c103402f88aa5a4406b84b9097a488c252402983ca4c4a00ac015007a00640078029005e40f4024824301264d1c05483330dbe1b9c13780f1227e3e142e3817700ea452c8ac8511038101261778955267656246b895d5003500a69b88028805f0054007803d05de012489f83ed21ca5a8c99d9589005e35c2024c049002a003c00c8849067a56349a381d680930054007803d01d2251c02e837f06f6024c484832d01524c5c0f74015802a43940c4819b07da42dc81e95d1227d0056024803d1e0e012c0b1815b02c205548ac903d031e44fc84181a929fe2294484915d0922125400a910d22aa452c21f85110289012e01e82352b5101267c0819f035643942ca915c807b0064000804f07ca43940b0804b007a00ac0d2833f055e03e48f79589027e084201ec00100963e0414f804f003200f4024404b80960f9487280e7009e043402e8235001d01764a391ee8097013c1f290e502c200ac049804f07ca43940b0802b01ce0e141cb91d30096019402e404f809e44fa032c1d11a11008601080be80bb00640eb405b8026061a026c01901e501260eb804d001d00f60eb933b001d00be192801b019e1a8404d40258b060092009c06500ba05bc10c871f00261c1c360802f0002025c029822d042a4fa4024805b0b49004e077805d02de01940f5803d0432212c33d864b0d4617a433a81712bce586c000929927d2004c8fa403d830220f42c1803d032611842bf8201258e065c55840659cee05e41c4818080bb0634052803f032603bc08f88b3013e4aca023c399030100f60c083a103d900d6047800e805b230c6e988b68033011c1cd83a10716024c193801903020bd41d080190302011c1cf839b012600b41eb828905260a545508aa902d22a7cb5e8a9c805b56cc1d791ef271e4dc499d829502ce2a8401a810102d20edc54f86850b0e2aa200cc3a10736011c049839f003200b401a870f1682159c595402d8032011c1d0838b0736024c193802d0e3e587437a83af0b0613dc1de803d107e1c3c0b38b41001a2c7423080af039204b42bf8b36807b011c1d0838b0736024c193961d073e00f40528084805b06b41d0838b0736011c0498327073e135c0b3802d1542040455483bb262100b60d684d702ce4d1c38783ad168200349888b50803306b41d0838b0736011c04983270e9e0e7c37c8019005a017455484d702724d1c0b383e3010e2d6c42b8b250f5a2c5492e8b3280bb00b437c8653008e06b41d0839b01261c7c37a806500ba20fa032c5830736011c1d080930e3e1bd427b839f1542517c54d402d8032011c0d683a10736024c1cf8035107e00b438f86f500bb15fc9c0402dac0e2cca00cc6f90ca616cc02381ad2b060e841c5839b01260c9c1cf875d0782135c925801924c2158c01a802d02d2083c04180910cde577a016c39f07420f0437c86530032498401a839b012600b4031807a805b0e842d983c10032497c44c884d00ba1be43299261008e0e2c1cd8093064e06b43ae84d702ce00b4573952f07de018c06d8b44805b06b43ae83a107160e6c0238093064e0e7c01a934707c60f0492f8899251a368c44b92970faa19f438984d702ce1d3cb5e84fd1b8a0194a97812d07da07e41b0823b0059019603380788033011c1d0838b0736024c19381ad0eba135c0b383c10df2194c1cf806500e639c48ff80192a5e2b9cb5e8ae280e7011c1d0838b0736024c19381ad07820e7c28d807300321c5c37c865323fd01961e086f90ca606b41d0838b0736011c0498327073e0194039871723fe00663ae9583006a018c9a383e300f61c8c107821f0dea1a5400c407b818e2cea039c3c107422b9c6218ae280cb)) (q (ReplayFast.packedGroup 6 0x244ada80310075004e008859b0016003c0068005008a08d40448013064a4cec021834a802700142cd808f0022003c026896906f500462cc80050039002e00681d100150026004800501490026008800d0012009a008c00d000a003c3a7809f007e018c00f80130626005453681b72b2a00441f14015800a027c3a7863f14d9003e62c800c800b014c002873f002a00140068053004d001600295750019002eb5180ff187d00162cc8235001a005404580e723a6005c005894712d20deca7f82352a5a19bc002805300b6122407391d3002e261c065800e802f020c03b95db022d003611a801300a6003400b8755122d005e11a8053002600340028de90212005c48b8ec103563d7a00bc01300ae06547608020801f16641bc80530106003c5f8952d29fe0ab439e895500aa016a00ac59b046a004c0de8009001b062c006400f81ce2812000c019002e061400081d9003e018c0e3871509fa003cb1880150372021c068401580320764000803f034e005c0c28063003e071c27e92e90ee2226c38a820d033a48ac3108a1f0381003e00780130032005c0c283d103a9003e0078001003e006400d8325002e061400a81d70002071c38a8023077600941d78889047208f403981ba804b00640ec81c709fa005c0c287152b32059c6e285850371008e00c81d48037024c00c8015072e075a00bc001000d00560078019000200540038184802b00640ec82890e9e000400a808d00ea130c03d81bb0e2619f400c81a7249a070200ac0010032076403181b9003e35ec0e340038e9e0042000c0190052003c005800300020f4c05d8289075e0eb40d6874f033a08340e3818503aa1c540ba82f91132225c44a889d10964a5c3b980150cde005c0dd91dd1d9606e402080d1013a56e42d385f30be2134401181d90a8207040a192790dfe46841a883f2802f003c005818502ea225c3ea8003000207541e980bb075e1f7c2e780d10e1e024a00ac029001e002c0c281c7034e076428481c08003000c007800b000200640c2867702ea22644258017002a08ccadc86a3137e0eba00bc0290032071c0ec84fd001e002c0c281cb2676024c0ba88970e2a1d1400081b908c2272c1d181bb02ce0df418c8ecb002d0056007800b003206140e5874f0f5a0ebc1df8014800300642f48029001e002c0e3818503961c5402c81752676225c04987d500563f140fd81d500de09c42a283bb2cce4ebc886800102560bf417c821c800700a4007800b002600640e38185039605d444b87d500064cec01240038052003c0058019030a05d444b87d50026071c012800f00160f8c014800f06e2002c00c818500b20cbc0e583ab0fd2004c0e3817511361ebc1e0883f02ce017c38780d10082225c3ea889910961c54106801b009218f40fc83ef07da262c1b085f1000500ae0079347262a02ea014c01900a206142c0857d00260f040ba889524a2225c00781cb03b206e40e095cd02ce075438b883f012607543ea93af03aa0c6c19780132b9a25cc0d7803302063b0a00bca2701a100262cb859b00a6042c004815f0e7a04741b580c11cda27c2004c597046a261c2cd8009021603fcac980290056115462c83770016005c06a83e302f6011c01c84e3022a03740a480710b86513200bc017001100ae04b808080530de43214009846a004caad859b00124ddc2054009801208d40028029022239b2014c59b08cd009eabb85a4802f08c403b802706ee005cabc874f005600b4014807700a60abc605806f04e209cc08e8a6d009a1cf2016c053000a004c73694ff04424f2c3768a4101d24e0402786190b4900ae03b8017004e002c023805306f2492cabc874f00fa1eb426d9429098e4fbc1108a4100564b741538037082900ae00b80132aa2555c027804d00d61cf2014c01700ee009c00580470e9e08c4122805300520aac016802b14d900b603b83791c4100a603b8379295a24241378077004e014c00b924b005629b48ea92d3023a00f40d9802f0e79009e03b8379002e1d3c003804700ea08c40338087004d00960498b4d03a900860898f328023019c14280a100ba026404d80f5010a004200dc0210d320064009801b02fe0f04b5d889524a207540098389073a082c08087c50236039410440218032006c02381d480370064003800b04160e240ea400d835a028c0648814800f001c054857f0069001e009857f0e9a1c7c0318053003600340be8077001e1c241ec8006803716642cd8024801b39dc029858300c61c7c009857f0e9a006c010800d0e121bd41ec93810059006e00e873502ca165c022801b0a89008600990d900c23f740148021215e06bc83e4061802606c40da90af062641f202dd27d0b1d015e0c88106805700ac0ad8069122e4f2c34e40518016003a027c5b511ae066c06c404d82c600aa023c0050b1d008e15d805702e5004e00c805b03ce1c5c1dd8013031a00fc08f90770325004e0098047025d004e02d81e70e2e0eec91688991096213401180ef0c9601840c6804f00a205c400985e91c9e0132028c64b289217ac026c04d0b764ab410991c1023d004e0328061064a004c02884d680cb018400983e303d64cec06280f280a31d3c3908709064a0f144dc85312701013e03083250026016c0f387170776008c077864b05de013c46a81710bd2014499d931500c9) (q (ReplayFast.packedGroup 1 0xc025957512a9000e007800d0016073c002800700060f8a005c01301da166c005800d001e1d3c002809f00c600fcad4951d2b5a53fc0b18ed10102) (ReplayFast.packedGroup 0 0x2001400180070011000e007800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29604 : (runProg 6 (evenMask 217) (s29604,get4 s29604 0) p29604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29604 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R (R Z7052 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4529,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5065 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R (R Z5764 u106 106) u109 109),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3866,Z7261,(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R (R Z4741 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,(R Z5216 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2819 53),Z6122,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4056,(R (R Z7500 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1211,(R Z4822 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R Z5395 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6578,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4273 u106 106),Z7833,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1498 u94 94),Z4932,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z5550 u106 106),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3359,(R (R Z6855 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7076,(R u65 Z28 65)⟩,⟨Z889,(R Z4584 u106 106),Z889,Z889⟩,⟨Z1789,(R Z5100 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z5807,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3898,Z7302,(R Z275 u78 78)⟩,⟨(R u30 Z1093 30),(R (R Z4760 u78 78) u109 109),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1974,(R Z5260 u109 109),Z1974,Z1974⟩,⟨(R Z2880 u64 64),(R (R Z6232 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4104,Z7612,(R Z490 u106 106)⟩,⟨(R u57 Z1250 57),(R Z4855 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u47 47),(R Z5452 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6686 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z667,(R (R Z4330 u91 91) u106 106),Z667,Z667⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z4964 u91 91),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 Z2495 112),Z5577,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3425,Z6902,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,Z7148,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R Z4641 u109 109),Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5140 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z5871,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,(R Z4001 u78 78),(R (R Z7387 u64 64) u128 128),Z329⟩,⟨Z1137,(R Z4782 u78 78),Z1137,Z1137⟩,⟨Z2013,(R Z5323 u91 91),Z2013,Z2013⟩,⟨(R Z2909 u128 128),Z6342,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4150 u106 106),Z7708,(R u4 Z548 4)⟩,⟨Z1329,(R (R Z4877 u78 78) u109 109),Z1329,Z1329⟩,⟨Z2242,(R (R Z5484 u91 91) u109 109),Z2242,Z2242⟩,⟨Z3105,Z6742,Z3105,Z3105⟩⟩,⟨⟨Z722,Z4398,Z722,Z722⟩,⟨(R u32 Z1563 32),Z4997,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2585,(R Z5671 u106 106),Z2585,Z2585⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R (R Z7187 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z5168 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4025 u78 78),Z7457,(R u68 Z365 68)⟩,⟨Z1175,(R (R Z4802 u78 78) u91 91),Z1175,Z1175⟩,⟨(R u112 Z2064 112),(R Z5363 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2935 121),Z6418,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4198,Z7799,(R u68 Z589 68)⟩,⟨Z1366,Z4905,Z1366,Z1366⟩,⟨(R Z2321 u47 47),Z5528,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3233 u64 64),Z6780,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 Z744 111),(R Z4484 u109 109),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R Z1603 u96 96),(R Z5032 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2660,Z5721,Z2660,Z2660⟩,⟨Z3591,Z7004,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7061,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5073 u91 91),Z1735,Z1735⟩,⟨(R u124 Z2706 124),(R Z5778 u106 106),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,Z7279,(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),(R Z4746 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z5224,Z1957,Z1957⟩,⟨(R u117 Z2833 117),Z6142,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4066,Z7514,(R u65 Z428 65)⟩,⟨Z1221,(R (R Z4839 u78 78) u106 106),Z1221,Z1221⟩,⟨Z2145,Z5414,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6626 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u30 Z655 30),Z4293,(R (R Z7851 u64 64) u128 128),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z4938,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u111 Z2445 111),Z5555,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3376,Z6865,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7081 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z899,Z4597,Z899,Z899⟩,⟨Z1815,Z5109,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z5823 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3976 u78 78),(R (R Z7331 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1115,(R Z4767 u78 78),Z1115,Z1115⟩,⟨Z1981,(R (R Z5269 u106 106) u109 109),Z1981,Z1981⟩,⟨(R Z2884 u64 64),Z6278,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z500,Z4118,Z7656,Z500⟩,⟨(R u121 Z1271 121),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2220 111),(R Z5462 u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3086 124),(R (R Z6710 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u30 Z671 30),(R Z4346 u91 91),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u30 Z1520 30),(R Z4969 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5583,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,Z6910,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,Z7159,(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,Z4673,Z966,Z966⟩,⟨(R u68 Z1853 68),Z5147,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z5966,Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4006 u78 78),Z7400,Z334⟩,⟨Z1154,(R Z4787 u78 78),Z1154,Z1154⟩,⟨Z2026,(R Z5332 u109 109),Z2026,Z2026⟩,⟨(R u57 Z2917 57),Z6350,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4166,Z7772,(R u4 Z557 4)⟩,⟨(R Z1337 u94 94),(R (R Z4882 u78 78) u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5497 u91 91),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6749,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4406,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1568,Z5008,Z1568,Z1568⟩,⟨Z2607,(R Z5681 u109 109),Z2607,Z2607⟩,⟨Z3539,Z6941,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,Z7196,(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5179,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6042,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4033 u78 78),Z7462,(R u68 Z372 68)⟩,⟨Z1179,(R (R Z4807 u78 78) u91 91),Z1179,Z1179⟩,⟨Z2068,Z5371,Z2068,Z2068⟩,⟨(R u121 Z2939 121),Z6442,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z602,(R Z4222 u109 109),(R (R Z7807 u64 64) u128 128),Z602⟩,⟨(R Z1418 u60 60),(R Z4913 u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2355,Z5533,Z2355,Z2355⟩,⟨(R u111 Z3256 111),Z6785,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z748,Z4493,Z748,Z748⟩,⟨(R u32 Z1614 32),Z5045,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,Z5739,Z2666,Z2666⟩,⟨Z3601,Z7018,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R (R Z7067 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z859,(R Z4565 u106 106),Z859,Z859⟩,⟨(R Z1760 u106 106),Z5079,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2715,(R Z5785 u106 106),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R (R Z7292 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),(R Z4751 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z5229,Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,(R Z4082 u106 106),Z7571,Z440⟩,⟨Z1231,(R Z4845 u78 78),Z1231,Z1231⟩,⟨Z2151,(R Z5422 u91 91),Z2151,Z2151⟩,⟨Z2999,Z6638,Z2999,Z2999⟩⟩,⟨⟨Z659,Z4306,Z659,Z659⟩,⟨(R u30 Z1508 30),Z4948,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z5561 u109 109),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3386,Z6874,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,Z7103,(R u4 (R u1 Z37 1) 4)⟩,⟨Z911,Z4620,Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z5128 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z5833 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,(R Z3984 u78 78),(R (R Z7352 u64 64) u128 128),Z302⟩,⟨(R Z1124 u94 94),(R Z4772 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2003 u47 47),Z5283,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2895,Z6294,Z2895,Z2895⟩⟩,⟨⟨Z515,Z4126,Z7669,Z515⟩,⟨(R u30 Z1299 30),(R (R Z4866 u78 78) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u111 Z2226 111),(R (R Z5471 u91 91) u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 Z3093 124),Z6727,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z707,(R Z4354 u91 91),Z707,Z707⟩,⟨(R u32 Z1555 32),Z4974,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5655 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3467,Z6917,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R (R Z7169 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z970,Z4685,Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5153 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z5986,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4011 u78 78) u106 106),(R (R Z7422 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1158,(R (R Z4791 u78 78) u109 109),Z1158,Z1158⟩,⟨Z2040,Z5339,Z2040,Z2040⟩,⟨(R u57 Z2926 57),Z6378,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4176,(R (R Z7781 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1344,(R Z4893 u78 78),Z1344,Z1344⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5504 u91 91),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3158,Z6766,Z3158,Z3158⟩⟩,⟨⟨(R u111 Z735 111),Z4418,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1572,(R (R Z5013 u106 106) u109 109),Z1572,Z1572⟩,⟨Z2613,Z5700,Z2613,Z2613⟩,⟨Z3568,Z6964,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,Z7218,(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z5188,Z1935,Z1935⟩,⟨Z2805,Z6078,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z379 68),(R Z4041 u78 78),(R (R Z7473 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u32 Z1184 32),(R (R Z4812 u78 78) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2073 112),(R Z5378 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2943 121),Z6470,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z620,Z4245,(R (R Z7814 u64 64) u128 128),Z620⟩,⟨Z1447,Z4919,Z1447,Z1447⟩,⟨Z2365,Z5538,Z2365,Z2365⟩,⟨Z3337,Z6789,Z3337,Z3337⟩⟩,⟨⟨Z752,Z4505,Z752,Z752⟩,⟨(R u32 Z1623 32),Z5050,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2678,Z5752,Z2678,Z2678⟩,⟨Z3620,(R (R Z7030 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7071,(R u65 Z24 65)⟩,⟨Z882,(R Z4572 u106 106),Z882,Z882⟩,⟨(R Z1764 u106 106),Z5086,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),(R Z5794 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3884,Z7298,Z249⟩,⟨(R u30 Z1084 30),(R Z4756 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1970,Z5247,Z1970,Z1970⟩,⟨(R u117 Z2848 117),Z6198,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z464,(R Z4092 u109 109),(R (R Z7587 u64 64) u128 128),Z464⟩,⟨Z1235,(R Z4850 u78 78),Z1235,Z1235⟩,⟨Z2161,(R Z5429 u91 91),Z2161,Z2161⟩,⟨(R u57 Z3013 57),Z6658,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z663,(R Z4314 u91 91),Z663,Z663⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z4956 u91 91) u106 106),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5572,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R Z4629 u109 109),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5134,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z5859,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z321,(R (R Z3992 u78 78) u91 91),Z7373,Z321⟩,⟨(R Z1128 u94 94),(R (R Z4776 u78 78) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 Z2008 111),Z5308,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2904,Z6314,Z2904,Z2904⟩⟩,⟨⟨(R Z543 u91 91),Z4141,Z7683,(R Z543 u91 91)⟩,⟨Z1312,(R Z4871 u78 78),Z1312,Z1312⟩,⟨(R u111 Z2233 111),(R Z5477 u91 91),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6735,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z713,(R Z4368 u91 91),Z713,Z713⟩,⟨(R u32 Z1559 32),Z4991,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2581,(R Z5663 u106 106),Z2581,Z2581⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,Z7179,(R u68 Z160 68)⟩,⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,Z5161,Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z6006,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4016 u78 78),Z7440,(R u4 Z351 4)⟩,⟨Z1164,(R Z4797 u78 78),Z1164,Z1164⟩,⟨(R Z2056 u48 48),Z5358,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2931 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4186,(R (R Z7790 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1355,(R Z4899 u78 78),Z1355,Z1355⟩,⟨(R Z2316 u47 47),(R Z5522 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6773,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4474 u106 106),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1599,Z5025,Z1599,Z1599⟩,⟨Z2639,(R (R Z5709 u106 106) u109 109),Z2639,Z2639⟩,⟨Z3579,Z6978,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3840,Z7234,(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),(R (R Z4736 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z5196,Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z6102,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4046 u78 78),Z7479,(R u1 Z395 1)⟩,⟨(R u32 Z1191 32),(R Z4817 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),Z5386,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4254 u91 91),Z7823,(R Z646 u78 78)⟩,⟨Z1487,Z4926,Z1487,Z1487⟩,⟨(R u112 Z2388 112),(R (R Z5543 u106 106) u109 109),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩,⟨⟨(R u32 Z766 32),Z4512,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1689 65),Z5059,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R Z5759 u106 106),Z2693,Z2693⟩,⟨Z3641,Z7038,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,Z7053,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4530,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5067,Z1712,Z1712⟩,⟨(R u124 Z2700 124),(R (R Z5766 u106 106) u109 109),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R (R Z7264 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),(R Z4742 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1952,(R Z5220 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2820 53),Z6126,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4058,Z7503,(R u65 Z422 65)⟩,⟨Z1212,(R Z4824 u78 78),Z1212,Z1212⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5396 u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2956 57),Z6588,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4274 u106 106),(R (R Z7839 u64 64) u128 128),(R Z651 u109 109)⟩,⟨Z1499,Z4933,Z1499,Z1499⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z5551 u109 109),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7077,(R u65 Z29 65)⟩,⟨Z890,(R Z4586 u106 106),Z890,Z890⟩,⟨Z1805,Z5103,Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z5809,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3914 u91 91),Z7303,(R Z276 u78 78)⟩,⟨Z1103,(R Z4762 u78 78),Z1103,Z1103⟩,⟨Z1975,Z5262,Z1975,Z1975⟩,⟨(R Z2881 u64 64),Z6234,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4108,(R (R Z7629 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1256,(R Z4857 u78 78),Z1256,Z1256⟩,⟨(R Z2215 u47 47),(R (R Z5454 u91 91) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6688 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u30 Z668 30),(R Z4336 u91 91),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u30 Z1517 30),(R Z4965 u91 91),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 Z2498 112),Z5579,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z950,(R Z4642 u109 109),Z950,Z950⟩,⟨(R u4 Z1838 4),Z5142,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z5954,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,(R Z4002 u78 78),Z7388,Z330⟩,⟨Z1146,(R Z4783 u78 78),Z1146,Z1146⟩,⟨(R u111 Z2014 111),(R Z5325 u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2910 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4157 u109 109),(R (R Z7711 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1330,(R (R Z4878 u78 78) u109 109),Z1330,Z1330⟩,⟨Z2244,(R (R Z5486 u91 91) u109 109),Z2244,Z2244⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6743,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4400,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1565,Z5000,Z1565,Z1565⟩,⟨Z2599,Z5675,Z2599,Z2599⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,Z7190,(R u68 Z165 68)⟩,⟨(R u4 Z989 4),Z4706,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),(R Z5170 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4028 u78 78),Z7459,(R u68 Z366 68)⟩,⟨Z1176,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1176,Z1176⟩,⟨(R u112 Z2065 112),Z5364,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2936 121),Z6422,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,Z7801,(R u68 Z590 68)⟩,⟨Z1367,Z4907,Z1367,Z1367⟩,⟨Z2348,Z5530,Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),Z6781,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z745,Z4489,Z745,Z745⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5034 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,Z5723,Z2661,Z2661⟩,⟨Z3593,Z7005,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3683,Z7062,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z5074,Z1738,Z1738⟩,⟨(R u124 Z2707 124),(R Z5781 u106 106),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R (R Z7282 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),(R Z4747 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1959,(R Z5225 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z6146,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4068,(R (R Z7521 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1224,(R Z4840 u78 78),Z1224,Z1224⟩,⟨Z2147,Z5417,Z2147,Z2147⟩,⟨(R u121 Z2977 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z656,Z4294,Z656,Z656⟩,⟨(R u32 (R u30 Z1504 30) 32),Z4940,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u111 Z2446 111),Z5557,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3380,(R (R Z6868 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,Z7084,(R u65 Z33 65)⟩,⟨Z901,Z4598,Z901,Z901⟩,⟨Z1816,Z5113,Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z5826 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R Z3978 u78 78),Z7339,Z281⟩,⟨Z1118,(R Z4768 u78 78),Z1118,Z1118⟩,⟨Z1984,(R Z5275 u106 106),Z1984,Z1984⟩,⟨(R Z2885 u64 64),Z6280,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z503,Z4120,(R (R Z7659 u64 64) u128 128),Z503⟩,⟨(R u121 Z1279 121),(R (R Z4862 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3087 124),(R (R Z6712 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u30 Z672 30),(R Z4350 u91 91),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u30 Z1525 30),Z4970,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5586,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z6911,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R (R Z7162 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z967 u91 91),Z4674,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5148 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z5970,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4008 u78 78),Z7402,(R u4 Z335 4)⟩,⟨Z1155,(R Z4788 u78 78),Z1155,Z1155⟩,⟨Z2030,Z5334,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6368,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4169,(R (R Z7775 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1338,(R Z4889 u78 78),Z1338,Z1338⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5498 u91 91),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6760,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z732,Z4413,Z732,Z732⟩,⟨Z1569,Z5010,Z1569,Z1569⟩,⟨Z2608,(R Z5685 u109 109),Z2608,Z2608⟩,⟨Z3540,Z6942,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,Z7197,(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),Z4718,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z5181,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2787 117),Z6050,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4034 u78 78),Z7463,(R u68 Z373 68)⟩,⟨Z1180,(R (R Z4808 u78 78) u91 91),Z1180,Z1180⟩,⟨(R u112 Z2070 112),Z5372,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2940 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z603,Z4230,Z7808,Z603⟩,⟨(R u124 Z1435 124),Z4915,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2356,(R Z5534 u109 109),Z2356,Z2356⟩,⟨(R u111 Z3257 111),Z6786,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 Z749 111),Z4494,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5046,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2667,Z5741,Z2667,Z2667⟩,⟨Z3613,(R (R Z7021 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7068,(R u65 Z21 65)⟩,⟨Z864,(R Z4566 u106 106),Z864,Z864⟩,⟨Z1761,(R Z5080 u109 109),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z5788 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3881,Z7294,Z225⟩,⟨(R u117 Z1067 117),(R Z4752 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5231,Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z6170,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z459,(R Z4084 u106 106),Z7574,Z459⟩,⟨(R Z1232 u96 96),(R Z4847 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2154,(R (R Z5423 u91 91) u109 109),Z2154,Z2154⟩,⟨(R u57 Z3010 57),(R (R Z6650 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4307,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1509 30),Z4950,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z5562 u109 109),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3412,(R (R Z6880 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z7114,(R u4 (R u1 Z38 1) 4)⟩,⟨Z913,(R Z4625 u109 109),Z913,Z913⟩,⟨(R u4 Z1825 4),Z5129,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z5837 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,(R Z3986 u78 78),Z7365,Z303⟩,⟨Z1125,(R Z4773 u78 78),Z1125,Z1125⟩,⟨Z2004,(R Z5288 u109 109),Z2004,Z2004⟩,⟨Z2897,Z6298,Z2897,Z2897⟩⟩,⟨⟨Z517,(R Z4130 u91 91),(R (R Z7672 u64 64) u128 128),Z517⟩,⟨(R u30 Z1300 30),(R (R Z4867 u78 78) u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u111 Z2228 111),(R (R Z5472 u91 91) u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3094 124),(R (R Z6730 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z708,(R Z4355 u91 91),Z708,Z708⟩,⟨(R u32 Z1556 32),Z4975,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2560,Z5657,Z2560,Z2560⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R (R Z7172 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),Z4686,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5156 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),Z5994,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4012 u78 78) u106 106),Z7425,(R u4 Z345 4)⟩,⟨Z1160,(R Z4793 u78 78),Z1160,Z1160⟩,⟨(R Z2052 u48 48),Z5352,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),Z6382,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4181,Z7783,(R u68 Z574 68)⟩,⟨Z1346,(R Z4894 u78 78),Z1346,Z1346⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z5505 u91 91),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3179 u64 64),Z6767,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z736,Z4470,Z736,Z736⟩,⟨Z1593,(R Z5016 u106 106),Z1593,Z1593⟩,⟨Z2623,Z5704,Z2623,Z2623⟩,⟨Z3574,Z6967,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,Z7223,(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),(R Z4733 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5189,Z1937,Z1937⟩,⟨Z2806,Z6082,Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4043 u78 78),Z7474,Z387⟩,⟨Z1186,(R Z4814 u78 78),Z1186,Z1186⟩,⟨(R u112 Z2076 112),(R Z5380 u106 106),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2944 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4246,Z7819,Z621⟩,⟨(R u30 Z1450 30),Z4920,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2366,Z5540,Z2366,Z2366⟩,⟨Z3339,(R (R Z6792 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R (R u32 Z1631 32) u64 64),Z5052,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2679,(R (R Z5753 u106 106) u109 109),Z2679,Z2679⟩,⟨Z3633,(R (R Z7033 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7073,(R u65 Z25 65)⟩,⟨Z885,(R Z4574 u106 106),Z885,Z885⟩,⟨Z1765,Z5087,Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z5795 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3885,Z7299,Z250⟩,⟨(R u30 Z1087 30),(R Z4757 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,(R Z5248 u106 106),Z1971,Z1971⟩,⟨Z2859,Z6210,Z2859,Z2859⟩⟩,⟨⟨Z469,Z4097,Z7601,Z469⟩,⟨(R u57 Z1239 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5430 u91 91),Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R (R Z6670 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4322 u91 91),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z4958 u91 91) u109 109),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5573,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3420,Z6897,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,Z7141,(R u68 (R u65 Z64 65) 68)⟩,⟨Z926,(R Z4630 u109 109),Z926,Z926⟩,⟨(R u4 Z1833 4),Z5137,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z5862,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,(R Z3993 u78 78),(R (R Z7376 u64 64) u128 128),Z323⟩,⟨Z1129,(R Z4778 u78 78),Z1129,Z1129⟩,⟨Z2010,Z5312,Z2010,Z2010⟩,⟨(R Z2906 u128 128),Z6322,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4142,(R (R Z7684 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1316,(R Z4872 u78 78),Z1316,Z1316⟩,⟨(R u111 Z2234 111),(R Z5479 u91 91),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6736,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z716,Z4374,Z716,Z716⟩,⟨(R u32 Z1560 32),(R Z4992 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2582,(R (R Z5664 u106 106) u109 109),Z2582,Z2582⟩,⟨Z3475,Z6927,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,Z7180,(R u68 Z161 68)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5163,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6010,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4017 u78 78) u109 109),(R (R Z7443 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1165,(R Z4798 u78 78),Z1165,Z1165⟩,⟨(R u112 Z2058 112),Z5359,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2932 121),Z6402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4190,Z7792,(R u68 Z583 68)⟩,⟨Z1358,(R Z4900 u78 78),Z1358,Z1358⟩,⟨(R Z2318 u47 47),Z5523,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6774,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u111 Z741 111),(R Z4476 u106 106),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5027,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2648,(R Z5712 u106 106),Z2648,Z2648⟩,⟨Z3585,(R (R Z6981 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3841,(R (R Z7237 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1023,(R Z4737 u78 78),Z1023,Z1023⟩,⟨Z1945,(R Z5200 u109 109),Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z6106,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4048 u78 78),Z7484,(R u1 Z398 1)⟩,⟨(R u32 Z1197 32),(R (R Z4818 u78 78) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),Z5388,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),Z6498,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4260,Z7828,(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1495 u94 94),(R Z4927 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5546 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3353,Z6825,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u48 48),(R Z4514 u106 106),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1692 65),Z5061,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R Z5760 u106 106),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3642,Z7042,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7055,(R u1 Z8 1)⟩,⟨(R u1 Z825 1),Z4532,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,Z5071,Z1729,Z1729⟩,⟨(R u124 Z2701 124),(R (R Z5767 u106 106) u109 109),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,Z7274,(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),(R (R Z4743 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z5221 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6138,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4060,Z7508,(R u65 Z424 65)⟩,⟨Z1215,(R Z4825 u78 78),Z1215,Z1215⟩,⟨Z2141,Z5406,Z2141,Z2141⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6598 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z653,(R Z4282 u109 109),(R (R Z7842 u64 64) u128 128),Z653⟩,⟨(R u32 (R u30 Z1501 30) 32),Z4935,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z5553,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7078,(R u65 Z30 65)⟩,⟨Z895,(R Z4588 u106 106),Z895,Z895⟩,⟨Z1813,(R Z5105 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z5812,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z3966,(R (R Z7306 u64 64) u128 128),Z277⟩,⟨Z1105,(R Z4764 u78 78),Z1105,Z1105⟩,⟨Z1976,Z5266,Z1976,Z1976⟩,⟨Z2882,Z6258,Z2882,Z2882⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4113,(R (R Z7642 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),(R Z4858 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2216 111),(R Z5458 u91 91),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3036 121),(R (R Z6698 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4338 u91 91) u109 109),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1518 30),Z4967,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5580,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3428,Z6908,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,Z7154,(R u4 (R u1 Z92 1) 4)⟩,⟨Z956,(R Z4644 u109 109),Z956,Z956⟩,⟨(R u68 Z1848 68),Z5144,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z5958,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z332,(R Z4004 u78 78),(R (R Z7394 u64 64) u128 128),Z332⟩,⟨Z1151,(R (R Z4784 u78 78) u91 91),Z1151,Z1151⟩,⟨(R u111 Z2021 111),Z5328,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2911 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4158 u109 109),(R (R Z7729 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1335 u94 94),(R (R Z4879 u78 78) u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2246,(R Z5494 u91 91),Z2246,Z2246⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6744,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4402,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1566,(R Z5002 u106 106),Z1566,Z1566⟩,⟨Z2601,Z5676,Z2601,Z2601⟩,⟨Z3505,Z6938,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,Z7193,(R u68 Z166 68)⟩,⟨(R u4 Z990 4),Z4708,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z5171 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6034,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4029 u78 78),(R (R Z7460 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1177,(R (R Z4804 u78 78) u91 91),Z1177,Z1177⟩,⟨Z2066,(R Z5365 u109 109),Z2066,Z2066⟩,⟨(R u121 Z2937 121),Z6426,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4214 u106 106),Z7804,(R u68 Z592 68)⟩,⟨Z1394,Z4909,Z1394,Z1394⟩,⟨Z2353,Z5531,Z2353,Z2353⟩,⟨(R (R Z3235 u47 47) u64 64),Z6782,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 Z746 111),Z4490,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5035 u109 109),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2663,(R Z5728 u109 109),Z2663,Z2663⟩,⟨Z3595,(R (R Z7008 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,Z7063,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4554 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5076,Z1744,Z1744⟩,⟨(R u124 Z2709 124),(R Z5782 u106 106),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,Z7288,(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),(R Z4749 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,Z5226,Z1962,Z1962⟩,⟨(R u117 Z2835 117),Z6154,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4076,(R (R Z7538 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R (R Z4841 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2148,(R Z5420 u91 91),Z2148,Z2148⟩,⟨(R u121 Z2979 121),Z6630,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z657,Z4298,Z657,Z657⟩,⟨(R u30 Z1506 30),(R Z4942 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u111 Z2447 111),Z5558,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3382,Z6870,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7088,(R u65 Z34 65)⟩,⟨Z903,Z4613,Z903,Z903⟩,⟨Z1817,Z5114,Z1817,Z1817⟩,⟨(R u117 Z2738 117),(R Z5828 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z290,(R Z3980 u78 78),(R (R Z7342 u64 64) u128 128),Z290⟩,⟨Z1121,(R (R Z4769 u78 78) u91 91),Z1121,Z1121⟩,⟨(R Z1998 u47 47),(R Z5276 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2891,(R (R Z6290 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z512,Z4122,Z7663,Z512⟩,⟨(R u121 Z1280 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),(R (R Z5467 u91 91) u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3088 124),Z6716,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z705,(R Z4352 u91 91),Z705,Z705⟩,⟨Z1553,(R Z4971 u109 109),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5653 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3464,Z6913,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,Z7163,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z968 u91 91),Z4676,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5149 u106 106) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z5974,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4009 u78 78) u106 106),Z7407,(R u4 Z339 4)⟩,⟨Z1156,(R (R Z4789 u78 78) u106 106),Z1156,Z1156⟩,⟨Z2033,Z5336,Z2033,Z2033⟩,⟨(R u57 Z2921 57),Z6372,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4170,Z7778,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),(R Z4890 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5499 u91 91),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z733,Z4414,Z733,Z733⟩,⟨Z1570,Z5011,Z1570,Z1570⟩,⟨Z2610,(R Z5686 u109 109),Z2610,Z2610⟩,⟨Z3555,(R (R Z6945 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,Z7198,(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),Z4729,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5182,Z1924,Z1924⟩,⟨(R u117 Z2788 117),Z6054,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4035 u78 78),Z7464,(R u68 Z377 68)⟩,⟨Z1181,(R (R Z4809 u78 78) u91 91),Z1181,Z1181⟩,⟨(R u112 Z2071 112),(R (R Z5374 u106 106) u109 109),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2941 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,Z4238,(R (R Z7811 u64 64) u128 128),Z609⟩,⟨(R u124 Z1436 124),Z4916,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2357,Z5536,Z2357,Z2357⟩,⟨(R Z3259 u128 128),Z6787,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u111 Z750 111),Z4496,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5047,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2672,Z5745,Z2672,Z2672⟩,⟨Z3615,(R (R Z7026 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z7069,(R u65 Z22 65)⟩,⟨Z871,(R Z4569 u106 106),Z871,Z871⟩,⟨(R Z1762 u106 106),Z5082,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z5791 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3882,Z7295,Z228⟩,⟨(R u117 Z1069 117),(R (R Z4753 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5233,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z6174,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,Z4088,Z7576,Z461⟩,⟨(R Z1233 u96 96),(R Z4848 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2157,(R Z5425 u91 91),Z2157,Z2157⟩,⟨(R u57 Z3011 57),(R (R Z6652 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z661,Z4308,Z661,Z661⟩,⟨(R u30 Z1510 30),Z4951,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z5564 u109 109),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R Z4626 u109 109),Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z5130 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z5855,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z315,(R Z3988 u78 78),Z7366,Z315⟩,⟨(R Z1126 u94 94),(R (R Z4774 u78 78) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 Z2005 111),(R Z5290 u109 109),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2898,Z6302,Z2898,Z2898⟩⟩,⟨⟨(R Z540 u91 91),Z4134,(R (R Z7677 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1302,(R (R Z4868 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2230,(R Z5475 u91 91),Z2230,Z2230⟩,⟨(R u124 Z3098 124),Z6732,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z710,(R Z4361 u91 91),Z710,Z710⟩,⟨(R u32 Z1557 32),Z4977,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2576,Z5659,Z2576,Z2576⟩,⟨Z3470,Z6923,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,Z7173,(R u4 Z158 4)⟩,⟨(R u4 Z976 4),Z4688,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5157 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6000,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4013 u78 78),Z7430,(R u4 Z346 4)⟩,⟨Z1161,(R Z4794 u78 78),Z1161,Z1161⟩,⟨Z2053,Z5354,Z2053,Z2053⟩,⟨(R u57 Z2929 57),Z6394,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R (R Z7786 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1347,(R Z4896 u78 78),Z1347,Z1347⟩,⟨Z2302,(R Z5508 u91 91),Z2302,Z2302⟩,⟨(R Z3205 u128 128),Z6768,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u111 Z738 111),Z4472,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1594,(R Z5019 u106 106),Z1594,Z1594⟩,⟨Z2634,Z5707,Z2634,Z2634⟩,⟨Z3575,(R (R Z6970 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R (R Z7226 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),(R Z4734 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z5192,Z1939,Z1939⟩,⟨(R u53 Z2807 53),Z6086,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4044 u78 78),Z7475,(R u1 Z389 1)⟩,⟨(R u32 Z1187 32),(R Z4815 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2079,(R Z5381 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2945 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z637,Z4250,Z7821,Z637⟩,⟨Z1473,(R Z4922 u91 91),Z1473,Z1473⟩,⟨Z2367,Z5541,Z2367,Z2367⟩,⟨Z3341,(R (R Z6805 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z761 32),Z4508,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1659,Z5056,Z1659,Z1659⟩,⟨(R Z2691 u60 60),(R Z5756 u106 106),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3635,(R (R Z7036 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,Z7074,(R u65 Z26 65)⟩,⟨Z887,(R Z4581 u106 106),Z887,Z887⟩,⟨Z1782,(R Z5090 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2727 53),Z5802,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z254,Z3886,Z7300,Z254⟩,⟨Z1088,(R (R Z4758 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1972,Z5256,Z1972,Z1972⟩,⟨Z2871,Z6214,Z2871,Z2871⟩⟩,⟨⟨(R Z487 u78 78),Z4098,(R (R Z7604 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4853 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5448 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R (R Z6672 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z665,(R Z4324 u91 91),Z665,Z665⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z4960 u91 91),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2491 112),Z5575,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3422,(R (R Z6900 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R Z4632 u109 109),Z935,Z935⟩,⟨(R u4 Z1834 4),(R Z5138 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z5864,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z327,(R Z3994 u78 78),Z7379,Z327⟩,⟨Z1134,(R Z4779 u78 78),Z1134,Z1134⟩,⟨(R u111 Z2011 111),(R (R Z5319 u91 91) u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2907 u128 128),Z6326,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4146,(R (R Z7687 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1317,(R Z4874 u78 78),Z1317,Z1317⟩,⟨Z2235,(R (R Z5482 u91 91) u109 109),Z2235,Z2235⟩,⟨(R (R u124 Z3103 124) u128 128),Z6737,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z717,(R Z4382 u106 106),Z717,Z717⟩,⟨(R u32 Z1561 32),Z4993,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2583,(R Z5668 u106 106),Z2583,Z2583⟩,⟨Z3488,Z6928,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,Z7182,(R u68 Z162 68)⟩,⟨(R u4 Z984 4),Z4701,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5164,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),Z6014,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4018 u78 78) u109 109),Z7453,(R u4 Z353 4)⟩,⟨Z1169,(R (R Z4799 u78 78) u91 91),Z1169,Z1169⟩,⟨Z2059,Z5361,Z2059,Z2059⟩,⟨(R u121 Z2933 121),Z6406,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4194 u91 91),(R (R Z7793 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1363,(R Z4903 u78 78),Z1363,Z1363⟩,⟨(R Z2319 u47 47),(R Z5524 u109 109),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,Z6775,Z3211,Z3211⟩⟩,⟨⟨Z742,Z4478,Z742,Z742⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5030 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2649,(R Z5713 u106 106),Z2649,Z2649⟩,⟨Z3586,Z6988,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3854,Z7244,(R u1 Z182 1)⟩,⟨(R u53 Z1027 53),(R Z4739 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,(R Z5208 u91 91),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z6110,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4052,(R (R Z7485 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u32 Z1202 32),(R Z4820 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),(R Z5392 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4266,(R (R Z7829 u64 64) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1496 u94 94),Z4928,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z5547 u106 106),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3355,(R (R Z6828 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u112 Z791 112),Z4520,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1694 65),(R Z5063 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2697 124),(R (R Z5762 u106 106) u109 109),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3647,Z7048,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7057,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5072,Z1734,Z1734⟩,⟨(R u124 Z2703 124),(R Z5777 u106 106),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R (R Z7277 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),(R Z4745 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z5223,Z1955,Z1955⟩,⟨(R u53 Z2822 53),Z6140,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4064 u91 91),(R (R Z7511 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1218,(R Z4838 u78 78),Z1218,Z1218⟩,⟨Z2143,Z5407,Z2143,Z2143⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6600 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z654,Z4290,(R (R Z7845 u64 64) u128 128),Z654⟩,⟨(R u32 (R u30 Z1502 30) 32),Z4936,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z5554,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3375,(R (R Z6862 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7080,(R u65 Z31 65)⟩,⟨Z897,(R Z4590 u109 109),Z897,Z897⟩,⟨Z1814,(R Z5107 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z5816,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3974 u78 78),Z7328,(R Z279 u78 78)⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨Z1977,(R Z5268 u106 106),Z1977,Z1977⟩,⟨(R Z2883 u64 64),Z6270,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4116,Z7652,Z493⟩,⟨(R u121 Z1270 121),(R (R Z4859 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z5460 u91 91),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R (R Z6700 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z670,(R (R Z4340 u91 91) u109 109),Z670,Z670⟩,⟨(R u30 Z1519 30),Z4968,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5582,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,Z6909,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z964 u91 91),(R Z4648 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),Z5146,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z5962,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z333,(R Z4005 u78 78),(R (R Z7397 u64 64) u128 128),Z333⟩,⟨Z1153,(R Z4785 u78 78),Z1153,Z1153⟩,⟨(R u111 Z2023 111),Z5331,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2914 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4165,(R (R Z7732 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1336 u94 94),(R (R Z4881 u78 78) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2264 u48 48),(R Z5495 u91 91),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6747 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4404,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1567,(R Z5004 u109 109),Z1567,Z1567⟩,⟨Z2602,Z5678,Z2602,Z2602⟩,⟨Z3538,Z6940,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,Z7194,(R u68 Z167 68)⟩,⟨(R u68 Z999 68),Z4713,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5178,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z6038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),Z7461,(R u68 Z371 68)⟩,⟨Z1178,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z5369,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2938 121),Z6430,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4220,Z7806,Z599⟩,⟨(R u32 Z1395 32),(R Z4911 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2354,(R Z5532 u106 106),Z2354,Z2354⟩,⟨(R Z3237 u47 47),Z6784,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 Z747 111),Z4492,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1611 32),Z5043,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,(R Z5730 u109 109),Z2665,Z2665⟩,⟨Z3596,Z7009,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,Z7064,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4560 u106 106) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5077,Z1750,Z1750⟩,⟨(R u124 Z2710 124),(R Z5784 u106 106),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R (R Z7289 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R Z4750 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z5227 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z436,Z4080,Z7542,Z436⟩,⟨(R Z1230 u96 96),(R Z4843 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2149,(R (R Z5421 u91 91) u106 106),Z2149,Z2149⟩,⟨(R u121 Z2981 121),Z6634,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4305,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1507 30),(R Z4944 u109 109),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z5560 u109 109),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3385,(R (R Z6873 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,Z4614,Z908,Z908⟩,⟨Z1818,Z5127,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z5830 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z301,(R Z3982 u78 78),Z7349,Z301⟩,⟨(R Z1123 u94 94),(R Z4770 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2001 u47 47),Z5281,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2892,(R (R Z6292 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z514,Z4124,(R (R Z7666 u64 64) u128 128),Z514⟩,⟨Z1288,(R (R Z4864 u78 78) u106 106),Z1288,Z1288⟩,⟨Z2225,(R (R Z5469 u91 91) u106 106),Z2225,Z2225⟩,⟨(R u124 Z3092 124),Z6725,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z706,(R Z4353 u91 91),Z706,Z706⟩,⟨(R u32 Z1554 32),Z4973,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3465,(R (R Z6916 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R (R Z7166 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R Z969 u91 91),Z4678,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5151 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z5978,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4010 u78 78) u106 106),(R (R Z7410 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1157,(R Z4790 u78 78),Z1157,Z1157⟩,⟨Z2036,Z5338,Z2036,Z2036⟩,⟨(R u57 Z2922 57),Z6376,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4174,Z7780,(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R Z4892 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u124 Z2278 124),(R Z5501 u91 91),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6764,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z734,Z4416,Z734,Z734⟩,⟨Z1571,(R Z5012 u106 106),Z1571,Z1571⟩,⟨Z2611,Z5696,Z2611,Z2611⟩,⟨Z3563,Z6959,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3831,(R (R Z7201 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z5186,Z1928,Z1928⟩,⟨(R u117 Z2789 117),Z6066,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4036 u78 78),Z7470,(R u68 Z378 68)⟩,⟨Z1182,(R (R Z4811 u78 78) u91 91),Z1182,Z1182⟩,⟨Z2072,(R Z5376 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z6458,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,Z4240,Z7813,Z615⟩,⟨(R (R Z1441 u91 91) u96 96),Z4917,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2358,Z5537,Z2358,Z2358⟩,⟨Z3331,Z6788,Z3331,Z3331⟩⟩,⟨⟨(R u111 Z751 111),Z4498,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5049,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2673,Z5748,Z2673,Z2673⟩,⟨Z3619,Z7027,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7070,(R u65 Z23 65)⟩,⟨Z879,(R Z4570 u106 106),Z879,Z879⟩,⟨(R Z1763 u106 106),Z5084,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),(R Z5792 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,Z3883,Z7296,Z248⟩,⟨Z1076,(R Z4754 u78 78),Z1076,Z1076⟩,⟨Z1969,Z5234,Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z6182,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z462,(R Z4090 u109 109),(R (R Z7577 u64 64) u128 128),Z462⟩,⟨(R Z1234 u96 96),(R (R Z4849 u78 78) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2160,(R Z5426 u91 91),Z2160,Z2160⟩,⟨(R u57 Z3012 57),Z6654,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u30 Z662 30),Z4310,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z4952 u91 91),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z5565 u109 109),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7120,(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,(R Z4628 u109 109),Z916,Z916⟩,⟨(R u4 Z1828 4),Z5132,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z5856,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z317,(R (R Z3990 u78 78) u91 91),(R (R Z7369 u64 64) u128 128),Z317⟩,⟨(R Z1127 u94 94),(R Z4775 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2007,Z5302,Z2007,Z2007⟩,⟨Z2901,Z6306,Z2901,Z2901⟩⟩,⟨⟨Z541,Z4136,(R (R Z7681 u64 64) u128 128),Z541⟩,⟨(R u30 Z1305 30),(R Z4870 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u111 Z2232 111),(R Z5476 u91 91),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6733,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z711,(R Z4362 u91 91),Z711,Z711⟩,⟨(R u32 Z1558 32),Z4978,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2577,Z5661,Z2577,Z2577⟩,⟨Z3471,Z6924,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,Z7176,(R u68 Z159 68)⟩,⟨(R u4 Z978 4),Z4689,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5159,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6002,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4014 u78 78),(R (R Z7433 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1163,(R Z4795 u78 78),Z1163,Z1163⟩,⟨(R Z2055 u48 48),(R Z5355 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2930 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4184,Z7787,(R u68 Z580 68)⟩,⟨Z1349,(R Z4897 u78 78),Z1349,Z1349⟩,⟨Z2304,Z5521,Z2304,Z2304⟩,⟨(R (R Z3206 u94 94) u128 128),Z6772,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z739,(R Z4473 u106 106),Z739,Z739⟩,⟨Z1595,(R Z5021 u109 109),Z1595,Z1595⟩,⟨Z2635,(R Z5708 u106 106),Z2635,Z2635⟩,⟨Z3577,Z6973,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z175,Z3839,Z7229,Z175⟩,⟨(R u68 Z1015 68),(R Z4735 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1940,Z5194,Z1940,Z1940⟩,⟨(R u53 Z2808 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4045 u78 78),(R (R Z7478 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u32 Z1190 32),(R (R Z4816 u78 78) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,(R Z5382 u109 109),Z2083,Z2083⟩,⟨Z2946,(R (R Z6491 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z639,Z4252,(R (R Z7822 u64 64) u128 128),Z639⟩,⟨Z1485,Z4923,Z1485,Z1485⟩,⟨Z2368,(R Z5542 u106 106),Z2368,Z2368⟩,⟨Z3351,Z6814,Z3351,Z3351⟩⟩,⟨⟨(R u32 Z764 32),Z4510,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u1 Z1663 1),Z5057,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u60 60),(R Z5757 u106 106),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3637,Z7037,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,Z7075,(R u65 Z27 65)⟩,⟨Z888,(R Z4582 u106 106),Z888,Z888⟩,⟨Z1787,(R Z5096 u91 91),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z5803,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z270,(R Z3894 u78 78),Z7301,Z270⟩,⟨(R u30 Z1090 30),(R Z4759 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1973,(R Z5258 u106 106),Z1973,Z1973⟩,⟨Z2878,(R (R Z6230 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4100,(R (R Z7611 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R Z4854 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),(R Z5450 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6674,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4328 u91 91),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z4962 u91 91),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2493 112),Z5576,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3424,Z6901,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7145,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z4634 u109 109),Z938,Z938⟩,⟨(R u4 Z1836 4),Z5139,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z5868,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z328,(R Z3996 u78 78),Z7384,Z328⟩,⟨Z1135,(R Z4780 u78 78),Z1135,Z1135⟩,⟨(R u111 Z2012 111),(R Z5321 u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2908,Z6330,Z2908,Z2908⟩⟩,⟨⟨Z546,(R Z4149 u106 106),(R (R Z7704 u64 64) u128 128),Z546⟩,⟨Z1328,(R Z4875 u78 78),Z1328,Z1328⟩,⟨Z2239,(R (R Z5483 u91 91) u109 109),Z2239,Z2239⟩,⟨(R (R u124 Z3104 124) u128 128),Z6741,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z719,(R Z4390 u109 109),Z719,Z719⟩,⟨(R u32 Z1562 32),(R Z4994 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2584,(R Z5670 u106 106),Z2584,Z2584⟩,⟨Z3489,(R (R Z6931 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,Z7184,(R u68 Z163 68)⟩,⟨(R u4 Z986 4),Z4702,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z5166 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),Z6022,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4020 u78 78) u109 109),Z7456,(R u68 Z361 68)⟩,⟨Z1172,(R (R Z4801 u78 78) u91 91),Z1172,Z1172⟩,⟨(R u112 Z2061 112),Z5362,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2934 121),Z6414,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4196 u91 91),Z7797,(R u68 Z587 68)⟩,⟨Z1364,Z4904,Z1364,Z1364⟩,⟨Z2320,Z5527,Z2320,Z2320⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z743,(R Z4482 u109 109),Z743,Z743⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5031 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2659,(R Z5715 u106 106),Z2659,Z2659⟩,⟨Z3589,(R (R Z6991 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3861,(R (R Z7247 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),(R Z4740 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R (R Z5214 u91 91) u109 109),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6118,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4053,(R (R Z7488 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1209,(R Z4821 u78 78),Z1209,Z1209⟩,⟨(R u121 Z2123 121),(R Z5393 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4270,(R (R Z7832 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1497 u94 94),(R Z4929 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z5549 u106 106),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3357,Z6852,Z3357,Z3357⟩⟩,⟨⟨(R u112 Z793 112),(R Z4522 u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u65 Z1698 65),Z5064,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,(R (R Z5763 u106 106) u109 109),Z2698,Z2698⟩,⟨Z3651,Z7049,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29604 ok29604)
