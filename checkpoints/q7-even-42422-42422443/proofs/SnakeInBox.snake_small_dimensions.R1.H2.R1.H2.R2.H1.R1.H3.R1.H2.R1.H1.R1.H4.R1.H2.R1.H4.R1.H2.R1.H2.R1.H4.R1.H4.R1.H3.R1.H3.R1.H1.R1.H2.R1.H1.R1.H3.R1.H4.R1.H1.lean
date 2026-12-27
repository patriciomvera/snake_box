import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s31018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 7010483402019495477262) (lf 90117)) (node (lf 3825541159) (lf 1026938371845161046) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 918833286070501428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 1117015860944044122) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767374980) (lf 3375473) (lf 8560172037099036901396) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1008901980485435422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385299) (lf 126450682986550) (lf 5973385299) (lf 5973385299)) (node (lf 16175194343) (lf 15234875406) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 127553684439066) (lf 14161240211)) (node (lf 136901614280857) (lf 1035953265466703902) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825607806998102042) (lf 9372026955618059157562) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980582645) (lf 1022413883576811558) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454295) (lf 138547525812278) (lf 114361557975096) (lf 18144022454295)) (node (lf 97926681115943860034904068) (lf 810743596075876398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025179297) (lf 9298167932724164952142) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443678942) (lf 7010402336126691033100) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1204359) (lf 3211591) (lf 8560081961807954444302) (lf 1204359)) (node (lf 15637881001) (lf 138547525812314) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945543) (lf 1144013269855010868) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958125) (lf 1144052852273938522) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 3539321) (lf 6493974572352735019030) (lf 112711552835723)) (node (lf 11879702697) (lf 125351036895262) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1135030259721961526) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507191877809) (lf 1130488178931875862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 1008901982968873006) (lf 114359947362336) (lf 118207768879251)) (node (lf 1532077) (lf 810742496966901804) (lf 1532077) (lf 1532077)) (node (lf 1024097) (lf 1080976068271833164) (lf 1024097) (lf 1024097)) (node (lf 7986798647) (lf 15235153968) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696838159) (lf 1135009369605242938) (lf 8560226107782356140102) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 8855274920576303972398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 131948912263252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 8559982881516640485388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3178841) (lf 122055320911886) (lf 1351813)) (node (lf 11068532859376786292748) (lf 1135032459349426276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750412361) (lf 9150611980239078457396) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194661) (lf 9298240003512342544486) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 8925921287) (lf 101165136543766) (lf 1187857)) (node (lf 837768498751226002) (lf 1080976068271767582) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 8855355991966666555450) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 1022407285701640218) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 963869285229969460) (lf 104464611000356) (lf 5973155865)) (node (lf 69823216705567) (lf 918828888023990316) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 8412724216084984234060) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905775325369) (lf 1130525565012131902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013838499) (lf 1144026464464650316) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1135002771931168814) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1117019159478976596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 8191210129628363997196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598041) (lf 3391845) (lf 6125057704176870785044) (lf 598041)) (node (lf 34637904994343) (lf 1144052852877934716) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 112155823800374) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676909) (lf 1022431474018287628) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 126452763508766) (lf 6125039693076896153626) (lf 11879456909)) (node (lf 34638441930775) (lf 1026938369496236062) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 8855401027962940342330) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056371) (lf 1022413883174158368) (lf 2056371) (lf 2056371))) (node (node (lf 102264984453258) (lf 117656670355510) (lf 8560145025396877279270) (lf 102264984453258)) (node (lf 1515697) (lf 9371909854331165917228) (lf 1515697) (lf 1515697)) (node (lf 123160269340878) (lf 113255738146894) (lf 123160269340878) (lf 123160269340878)) (node (lf 2072827) (lf 1044959922079203408) (lf 2072827) (lf 2072827))) (node (node (lf 8412526040113757855876) (lf 8926216276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 8486511197877514797142) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440943) (lf 5903633721598635327502) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 87970459942926) (lf 155655)) (node (lf 7046766629) (lf 1117010364258517078) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 927840484922605620) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 1080989262411497562) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3482023) (lf 8560262109091584475156) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1135002771930857502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385285) (lf 139646433132598) (lf 5973385285) (lf 5973385285)) (node (lf 17114718439) (lf 1022405086275698708) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704687637) (lf 1135001673023848492) (lf 90170691190816) (lf 5704687637)) (node (lf 1531963) (lf 1117019159478976542) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 927853679464792140) (lf 794715) (lf 794715)) (node (lf 16980549813) (lf 1022424878693253158) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 139647037456438) (lf 7969930293024530235454) (lf 18144022421519)) (node (lf 1026932878448541828) (lf 9371756733043346669614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709958062240) (lf 9372081009808703979598) (lf 123709958062240) (lf 123709958062240)) (node (lf 9408965512754617893054) (lf 8191020978444014092300) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3457359) (lf 101164599672846) (lf 1597579)) (node (lf 3959808043) (lf 1026943869403299936) (lf 3959808043) (lf 3959808043)) (node (lf 122609439695047) (lf 9371909858729212428340) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941675) (lf 9298194964217533874272) (lf 1941675) (lf 1941675))) (node (node (lf 918828891648401540) (lf 3391869) (lf 7969714098252183502870) (lf 918828891648401540)) (node (lf 16174686381) (lf 918836583665713182) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038389123694614) (lf 1144040757645852726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 1022408384944848918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117657945956486) (lf 1080959577006932014) (lf 127554087092256) (lf 117657945956486)) (node (lf 16980074669) (lf 94563637575724) (lf 16980074669) (lf 16980074669)) (node (lf 1024077) (lf 963882476483821644) (lf 1024077) (lf 1024077)) (node (lf 16712130775) (lf 1022425979412856888) (lf 16712130775) (lf 16712130775))) (node (node (lf 86441664369572614550798358) (lf 112155823800325) (lf 8560262142076933308496) (lf 86441664369572614550798358)) (node (lf 4899528773) (lf 918829987132964910) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 1026943867054456916) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326223) (lf 8191075021639542636556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3342681) (lf 7010438369321756573716) (lf 319495)) (node (lf 11611234445) (lf 1080990363332509798) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298454544) (lf 9371981916323250487348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389501029) (lf 9372081023002843512934) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 95666437472286) (lf 8560145016600784257046) (lf 5435957263)) (node (lf 11363716797751741530132) (lf 113255738097694) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191327264458147414166) (lf 927843783860142138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 1022421579353014298) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 1026919677798285319) (lf 114360215797796) (lf 14563877015)) (node (lf 69823216607263) (lf 8265069181109560524844) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909873183) (lf 9371954907919625748556) (lf 52232909873183) (lf 52232909873183)) (node (lf 136904835801273) (lf 1022425980218163268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351717) (lf 113258623877198) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 9298122879135705120814) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1135039055815114836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 8560181039900245147660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3359079) (lf 90169885884436) (lf 1384583)) (node (lf 34637770711055) (lf 963864884028997662) (lf 34637770711055) (lf 34637770711055)) (node (lf 8265082710607389065360) (lf 1026932871938015286) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9298240007367613317292) (lf 15234859020) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14027202705) (lf 138547525812254) (lf 8191075029336124031002) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1135024762163740702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 1035930175722438714) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1022435873407041568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102264984453258) (lf 123151745204229) (lf 127554489745446) (lf 102264984453258)) (node (lf 104465954111648) (lf 1116987273641672748) (lf 104465954111648) (lf 104465954111648)) (node (lf 139652943757518) (lf 8265105228598277226574) (lf 139652943757518) (lf 139652943757518)) (node (lf 1711436586065756268) (lf 1044959922616074328) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88858040197222780681601030) (lf 126452763508820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996941) (lf 98962086740020) (lf 5167996941) (lf 5167996941)) (node (lf 128108608659625) (lf 8486529212276024311894) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244337) (lf 7305586271203111387150) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 7305649321597894688782) (lf 548875)) (node (lf 11342766245) (lf 1135024762902249558) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 963869282075836468) (lf 43435743043599) (lf 43435743043599)) (node (lf 892971) (lf 1080990361923141722) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3473779) (lf 5903651740395191353366) (lf 10403045515)) (node (lf 62125695688745) (lf 1008905279020367902) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 123151745499190) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 1022425976996937748) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 95666571755566) (lf 7969822190140798730272) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 1135043453861691422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389353549) (lf 8855365009061525962828) (lf 8389353549) (lf 8389353549)) (node (lf 8523817079) (lf 1022439172344627238) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165839) (lf 963872583764852794) (lf 122058542137406) (lf 52229017165839)) (node (lf 98530627489893313900199942) (lf 1008901980485500974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 1035945568885194836) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8560145012202737745934) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1135030260326170720) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 1116991671688183860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958059) (lf 9298194966416557129828) (lf 1958059) (lf 1958059))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 6125057705276382412822) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 1080966172666970142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881991) (lf 1144050653250650166) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919390896) (lf 1022439171270885398) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 7674593222366639472676) (lf 2214797335)) (node (lf 16980025517) (lf 1144008871808253996) (lf 16980025517) (lf 16980025517)) (node (lf 69825498701915) (lf 9298122895628379537484) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 12348842040) (lf 2039929) (lf 2039929))) (node (node (lf 6509830175) (lf 112159112249420) (lf 127558247841886) (lf 6509830175)) (node (lf 5973286981) (lf 8855355985369596788782) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 1135030259721961556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 90169349013516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3490139) (lf 7010456383720266088468) (lf 1368199)) (node (lf 130304007577741) (lf 1144040758115811430) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 918836583665713206) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389500973) (lf 1022398488668962828) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 102263507337246) (lf 8560181045397803286550) (lf 3288604689)) (node (lf 12416622741) (lf 117653516222494) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 1008908577555513402) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 1022435873004388378) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1116991671687872519) (lf 8560081975002093977638) (lf 12416458905)) (node (lf 17114325167) (lf 1026915279752036396) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418591) (lf 9371972922318135263308) (lf 69825364418591) (lf 69825364418591)) (node (lf 9187586568371679461560) (lf 1022431477910601798) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274378863047984037892) (lf 1026933973664432206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 8412724199592309817390) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 1144052852273938516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 127552744914956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3506535) (lf 96766955749396) (lf 1384581)) (node (lf 97318524510375) (lf 1144008871808172062) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609772716176) (lf 1144026463994478646) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211023) (lf 1022401787338113038) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 94566925910060) (lf 101165404979226) (lf 10134659219)) (node (lf 1515577) (lf 126450683035678) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570696) (lf 1144016568389943354) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131093) (lf 15235022880) (lf 8121131093) (lf 8121131093))) (node (node (lf 270363) (lf 125353251864630) (lf 107763951239216) (lf 270363)) (node (lf 13624713411) (lf 8486511174787770613804) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 1008919572671840334) (lf 6510338081) (lf 6510338081)) (node (lf 14093884496544902529118) (lf 1044959923018727518) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427555) (lf 138547391594580) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167947789) (lf 1144013269854765108) (lf 5167947789) (lf 5167947789)) (node (lf 136904835915977) (lf 8855473100950141190230) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 82472901722126) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7674593210272011567118) (lf 1204357)) (node (lf 11879653541) (lf 126452763508826) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 1035926877187506228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811083) (lf 1135039055815114842) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3375481) (lf 7969687076654419230742) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 5637586974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775720983) (lf 136347495645238) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 1044959918052671508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447049751) (lf 95666437783598) (lf 8191210140623480274976) (lf 47832447049751)) (node (lf 12550758555) (lf 8264925065921484406828) (lf 12550758555) (lf 12550758555)) (node (lf 8389402709) (lf 112156226519116) (lf 8389402709) (lf 8389402709)) (node (lf 8523800679) (lf 1022418282294476848) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882915351) (lf 1026922978682372154) (lf 114362363281476) (lf 52228882915351)) (node (lf 118211393151171) (lf 7527109347266800336942) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 1144031961552699476) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 82472767504396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3408215) (lf 8560181040999756775438) (lf 303109)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 8486511179185817124916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056363) (lf 9372026978707803340900) (lf 2056363) (lf 2056363))) (node (node (lf 927820697673220230) (lf 3441023) (lf 91269531746326) (lf 927820697673220230)) (node (lf 3959873587) (lf 112155823800350) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 7896125300132025040954) (lf 135804250415255) (lf 135804250415255)) (node (lf 958547) (lf 15234940950) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 8560081973902582349860) (lf 3825410069)) (node (lf 34638576148511) (lf 8855274919476792344620) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001951) (lf 1080976068271882316) (lf 53332690001951) (lf 53332690001951)) (node (lf 13872496543863466033208) (lf 972881979761164350) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 1080976069681348684) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 95663552102446) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1117018059967332436) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 7231916387398939181068) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598023) (lf 3318163) (lf 6493974571253223391252) (lf 598023)) (node (lf 8707655931444491223180) (lf 1135043454465704056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 1080966172666970166) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177933) (lf 1022407284762116108) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 8926216222) (lf 118757322850326) (lf 10805715087)) (node (lf 12148056213) (lf 138546787287070) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769429) (lf 1116994970223018042) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 15234973722) (lf 2023635) (lf 2023635))) (node (node (lf 3959676955) (lf 112159112134710) (lf 8191183122324250886182) (lf 3959676955)) (node (lf 1564849) (lf 963864884297777196) (lf 1564849) (lf 1564849)) (node (lf 140202833862871) (lf 9372026965513663807564) (lf 140202833862871) (lf 140202833862871)) (node (lf 1024123) (lf 15235334214) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 1117005965339246599) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980291) (lf 9371981913024715604014) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498665) (lf 1117010363385856086) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457325) (lf 7010429358823966933006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3441003) (lf 8191210134026410508308) (lf 1646737)) (node (lf 131403519221903) (lf 918829986595848222) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 117653516222518) (lf 6107619411) (lf 6107619411)) (node (lf 7449927727) (lf 1022407284896333838) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 94566926155820) (lf 108861986488346) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 139646433181726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9150593986187843141784) (lf 9371972912422530613306) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566517) (lf 1022421580024102948) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214764557) (lf 136348368306230) (lf 122057602613296) (lf 2214764557)) (node (lf 55531042054213) (lf 9150666019036560490540) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 1117005965339344974) (lf 6510288929) (lf 6510288929)) (node (lf 115457101795695841518534718) (lf 5682236762817187397644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035923583082487942) (lf 117656670388310) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323533) (lf 8264979113515059462196) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 9298276023513268551766) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 8191048001141289992206) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 7674566188674247294990) (lf 155653)) (node (lf 7046766631) (lf 1035945570965700694) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697804) (lf 8265060178308352278580) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052579048063144) (lf 1135030259721961562) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3408241) (lf 107762072190996) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1026916379263352862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 131948912214070) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 16845488142) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1035922481221517356) (lf 6125057710773940551712) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1117018059967332382) (lf 16711622825) (lf 16711622825)) (node (lf 6510305365) (lf 9298276008120105762874) (lf 6510305365) (lf 6510305365)) (node (lf 16712114405) (lf 1022418281623388198) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 139646432886789) (lf 118759604551736) (lf 18144022454287)) (node (lf 918844288368394372) (lf 810743596478529582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025113761) (lf 9371954909019137376334) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555360443678910) (lf 78074720927756) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597575) (lf 3260743) (lf 96766553096206) (lf 1597575)) (node (lf 1400875) (lf 139646903238746) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 963869282344288308) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941731) (lf 8486529217773582450784) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 3187075) (lf 6789122477532624715798) (lf 774698310208405636)) (node (lf 16174686383) (lf 126450682740766) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 1144037459110920246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856721) (lf 1022405086409916438) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83573018345606) (lf 1026916381478387758) (lf 8191327234213792120864) (lf 83573018345606)) (node (lf 2072763) (lf 8264952087519248678956) (lf 2072763) (lf 2072763)) (node (lf 8389304397) (lf 1117004865827668044) (lf 8389304397) (lf 8389304397)) (node (lf 7986667575) (lf 16845766704) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882882575) (lf 1135009369739460666) (lf 114362497499206) (lf 52228882882575)) (node (lf 8486466157489772093574) (lf 9297996778346138517550) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 136347495645268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 84671790792716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3227993) (lf 127552879132686) (lf 1613957)) (node (lf 11068532857727317475340) (lf 1135032459483644004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192783) (lf 9371972909123995729972) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 9372026979807314968678) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 8926167047) (lf 7674701301061115166742) (lf 1140973581)) (node (lf 1482805) (lf 1135019264605519902) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 9298077849736501100602) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 1022408385213284378) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 98964972716084) (lf 8560172045895129923620) (lf 10268893333)) (node (lf 34638307647519) (lf 8265060173910305767468) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825364451415) (lf 8486511192379956658252) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 1044959920871243838) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476983971) (lf 113258623828046) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1144009971320127534) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1135033558256894036) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490079) (lf 104463000387596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 7231862348601457147924) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 783720896249823262) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 963882476215304246) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980484301) (lf 1022435872064864268) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 131950321729566) (lf 6493974574551758274586) (lf 14026940557)) (node (lf 31339772698647) (lf 1035945568885194782) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 9298122885732774887482) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859795) (lf 1022418281220735008) (lf 1859795) (lf 1859795))) (node (node (lf 10403070090) (lf 117656804573238) (lf 104464745218086) (lf 10403070090)) (node (lf 1515681) (lf 1008900880974168108) (lf 1515681) (lf 1515681)) (node (lf 139653010940118) (lf 1008919572671791182) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089211) (lf 15235416144) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 123154228576340) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9372080992216517935150) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 8855446079352376918102) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457327) (lf 6051207674188580175886) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 6125057700878335901710) (lf 548871)) (node (lf 3825606697) (lf 1117010364392734806) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 927840485325258804) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052578913616040) (lf 1117018059967332442) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403029131) (lf 3359091) (lf 118757188632596) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 98961684070430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385237) (lf 117653784674358) (lf 5973385237) (lf 5973385237)) (node (lf 16040911055) (lf 1022407285298987028) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 1144008872278605868) (lf 6789194540624220913696) (lf 83418980840614172431630340)) (node (lf 11585104751532957909034) (lf 1135033558256893982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107603021) (lf 8265069198701746569292) (lf 6107603021) (lf 6107603021)) (node (lf 16443547829) (lf 1022425978204897318) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121431) (lf 918836587491065914) (lf 114361960628286) (lf 34636831121431)) (node (lf 1026932878649892996) (lf 918829986595913774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709957996704) (lf 117653784674388) (lf 123709957996704) (lf 123709957996704)) (node (lf 3416479) (lf 81373255860236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3490127) (lf 7305766415188206534670) (lf 1335443)) (node (lf 11745468587) (lf 1035951068523839584) (lf 11745468587) (lf 11745468587)) (node (lf 122609439694991) (lf 1008905279020679220) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958115) (lf 9371981940512506298464) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3416479) (lf 8191075027137100775446) (lf 1171471)) (node (lf 132503030833297) (lf 102260219002910) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110882003) (lf 1135039055815114806) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587536) (lf 1130507970141470742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117657878806662) (lf 1116988374025961518) (lf 6789149506826970382372) (lf 117657878806662)) (node (lf 1482925) (lf 94564040228908) (lf 1482925) (lf 1482925)) (node (lf 1826911) (lf 8412679180088710447180) (lf 1826911) (lf 1826911)) (node (lf 17114783975) (lf 1022435875017654328) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572614550798350) (lf 112159112200268) (lf 118761215164496) (lf 86441664369572614550798350)) (node (lf 5436416071) (lf 918829987535618094) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 1035951066443415636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 87970325725196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3391835) (lf 7969669061156398088212) (lf 581639)) (node (lf 11879686309) (lf 1117019160351539302) (lf 11879686309) (lf 11879686309)) (node (lf 101553901350691461164236816) (lf 9150666023434607001652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 9298276037806919712880) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 98964972404766) (lf 104463671476246) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 1008919572671741982) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571222) (lf 9298086856935755857978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 1035926879268028468) (lf 127554355527716) (lf 10805780629)) (node (lf 11732412989545260630046) (lf 963864884029325356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451359) (lf 8486529206778466173004) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933528) (lf 1044942873944719428) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894308389) (lf 113258758094926) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1080959575597465646) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1144046255204073556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 114358605185036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3408231) (lf 7010510426915794632724) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 94564040146974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855378520966094717072) (lf 1035940071326974006) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1957999) (lf 16845471756) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 139646903238686) (lf 87971265249306) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1144031961552699422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 1080966172667232314) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 1022439171941974048) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 123154228576310) (lf 8560118009296671146032) (lf 102264984453258)) (node (lf 1597507) (lf 1135001672419590188) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8412679181188222074958) (lf 1843297) (lf 1843297)) (node (lf 16980549869) (lf 14496325720) (lf 16980549869) (lf 16980549869))) (node (node (lf 88859811084653856798556166) (lf 131950321729620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448837) (lf 1008905279020384308) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803303) (lf 8855464093750886432854) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309873) (lf 7674521152677973508110) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7674584203072756809742) (lf 286739)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 98962086985780) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 1117019159478976602) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3506547) (lf 6493947550754970746902) (lf 11476787339)) (node (lf 62125695688721) (lf 1080962874132037662) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775721043) (lf 125351037190198) (lf 52232775721043) (lf 52232775721043)) (node (lf 16040714415) (lf 1022431474555158548) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966046916740) (lf 837765197128482862) (lf 101165807632416) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 1144052852273938462) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 745549) (lf 9298086866831360507980) (lf 745549) (lf 745549)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030448159) (lf 102263507599418) (lf 127556100358206) (lf 52231030448159)) (node (lf 98531217785703672605851654) (lf 1080959575597170734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 1080981565829988436) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 6789077436038792790028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3260753) (lf 104463134605326) (lf 1089541)) (node (lf 11745452171) (lf 1135030260460388448) (lf 11745452171) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 1135006070466101300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859787) (lf 9371981942711529554020) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 3359103) (lf 6493992586751244533782) (lf 113811198713999)) (node (lf 1466419) (lf 1116994970222805022) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1144052852273938486) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367650955440) (lf 1130525562327777302) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410071) (lf 1144009971924451374) (lf 8560036937906308562980) (lf 3825410071)) (node (lf 138550948823212) (lf 7527109346167288709164) (lf 138550948823212) (lf 138550948823212)) (node (lf 53332690034719) (lf 9371909871923351961676) (lf 53332690034719) (lf 53332690034719)) (node (lf 66527500640313) (lf 15235219512) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528793625) (lf 1008918475643289676) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047028805) (lf 9371864819434403758126) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 1144037459110920276) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 7010510422517748121612) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3539291) (lf 7231817312605183361044) (lf 1630343)) (node (lf 11611185293) (lf 1144040758250029158) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353743) (lf 102260219002934) (lf 132506252353743) (lf 132506252353743)) (node (lf 7315497005) (lf 1022399588180606988) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 112159112134686) (lf 108861718052886) (lf 5436088337)) (node (lf 101716973625493) (lf 6040485918) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1026922976333430842) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 1022439171539320858) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1135006071070359604) (lf 96768163708966) (lf 14563942553)) (node (lf 140200551866543) (lf 1080958476085788716) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364353055) (lf 8855473095452583051340) (lf 69825364353055) (lf 69825364353055)) (node (lf 1121531562716496056) (lf 1022435875957178438) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 125906229436579) (lf 1026933973798649934) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 9298167915131978907694) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 1008923970718351446) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 5534689832924518449166) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3539303) (lf 101165002326036) (lf 1646725)) (node (lf 97318524510351) (lf 810743593928343582) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 113255335444534) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1130488178395004942) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 66524279136309) (lf 131948912263198) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 9298167921729048674362) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131061) (lf 16845635616) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111373) (lf 126452763508790) (lf 108863462883376) (lf 1812111373)) (node (lf 14161584323) (lf 9298167914032467279916) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1026933971449757774) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529086) (lf 16846143582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 783718705347707014) (lf 138546787287047) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 7527109350565335220276) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 9298194958719975735382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473717) (lf 5903651735997144842254) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8560036925811680657422) (lf 1335429)) (node (lf 15637749925) (lf 131950321729626) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929432590) (lf 1080962874132299828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811051) (lf 1144046255204073562) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3408249) (lf 8191048005539336503318) (lf 1155085)) (node (lf 97318524526761) (lf 117653515976734) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 138546787336246) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 15234924564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84022336846697872777953286) (lf 963865986695086126) (lf 8560145022098342395936) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 9371729710346070769708) (lf 105015911276699) (lf 105015911276699)) (node (lf 794709) (lf 1008918473160163404) (lf 794709) (lf 794709)) (node (lf 8523800663) (lf 1022431476434206768) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 1035930177802911802) (lf 8560262135479863541828) (lf 34636696870927)) (node (lf 127008023109831) (lf 837765193840148526) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 123151745499220) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 5903651734897633214476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3424599) (lf 108861181181966) (lf 565253)) (node (lf 1417261) (lf 1080989263820882020) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 9371954894725486215220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1663147) (lf 9298276031209849946212) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7010555464011580047382) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 112156226453534) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 918836584605384762) (lf 122609976631447) (lf 122609976631447)) (node (lf 958515) (lf 16845553686) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 927840488210939956) (lf 96768029491236) (lf 5972893717)) (node (lf 69823216705591) (lf 9297996777246626889772) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 1117004865827717196) (lf 69825498701903) (lf 69825498701903)) (node (lf 113643491687329514818043960) (lf 1022435875420307518) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123156108083344) (lf 1117004866700378188) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 1008901980485746734) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1135032458745249876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 8560081960708442816524) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3342687) (lf 7010483405318030360596) (lf 204817)) (node (lf 1433647) (lf 1144050653720461432) (lf 1433647) (lf 1433647)) (node (lf 132505178579145) (lf 1135009369000722486) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177901) (lf 1022408384273760268) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 9060433950) (lf 122055857782806) (lf 11879456911)) (node (lf 134702322458773) (lf 139646433132574) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 1135009369000935482) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023603) (lf 16845586458) (lf 2023603) (lf 2023603))) (node (node (lf 6107160603) (lf 113258623778870) (lf 8560118003799113007142) (lf 6107160603)) (node (lf 1564833) (lf 8265105209906579554348) (lf 1564833) (lf 1564833)) (node (lf 140202833862863) (lf 9298276018015710412876) (lf 140202833862863) (lf 140202833862863)) (node (lf 1040507) (lf 16845946950) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 9298239972726016966702) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 1135024762163773526) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522861) (lf 8559955861018387841038) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3457387) (lf 104463537258516) (lf 1384601)) (node (lf 96218744414351) (lf 95663149137950) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 6040485942) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 936826794463068174) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 963864887183458348) (lf 114359544709146) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 1026943867054456862) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454455960) (lf 9298194943326812946490) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564565) (lf 1022425978070679588) (lf 7852564565) (lf 7852564565))) (node (node (lf 270357) (lf 138546787041285) (lf 127555160834096) (lf 270357)) (node (lf 55531042086981) (lf 9372026947921477763116) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 1135020364117262414) (lf 6510223393) (lf 6510223393)) (node (lf 140204310388959) (lf 5903597691702104670220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1035923583015338118) (lf 1008923973201428566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 8855274923874838855732) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 9372081014206750490710) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 84671925010446) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 8191075022739054264334) (lf 548869)) (node (lf 3288670245) (lf 1035945571099918422) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 9150503893848021368884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855486620552901755048) (lf 1144037459110920282) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3441009) (lf 8560181044298291658772) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1080959575597105182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 136347495596086) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194319) (lf 1022399588717477908) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1080958477495304236) (lf 6493992592248802672672) (lf 1220629)) (node (lf 16711622809) (lf 1135032458745249822) (lf 16711622809) (lf 16711622809)) (node (lf 6510305357) (lf 9372080998813587701818) (lf 6510305357) (lf 6510305357)) (node (lf 16712114357) (lf 1022421580158320678) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636831121435) (lf 139646903238710) (lf 122058139484216) (lf 34636831121435)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 9298239990318203011150) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443547838) (lf 6493920523659648335884) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1204363) (lf 3293511) (lf 7010591488410552565774) (lf 1204363)) (node (lf 3154485291) (lf 1026943869269082208) (lf 3154485291) (lf 3154485291)) (node (lf 131406606508239) (lf 8265105214304626065460) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056429) (lf 9298185957018279116896) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 3219847) (lf 7010483406417541988374) (lf 918813498284261508)) (node (lf 132503030849681) (lf 136347495350302) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038939215151126) (lf 1144039658134208566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 1130491477466808342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 1026916381612605486) (lf 118757993938976) (lf 963853893275631750)) (node (lf 12550840493) (lf 837764092583657516) (lf 12550840493) (lf 12550840493)) (node (lf 696397) (lf 1135019264605585484) (lf 696397) (lf 696397)) (node (lf 17114800375) (lf 1022421581366280248) (lf 17114800375) (lf 17114800375))) (node (node (lf 52231030431767) (lf 1144016568860000314) (lf 118760544075846) (lf 52231030431767)) (node (lf 8486466157489704943750) (lf 9371783754641110941742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 138546787336276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 6051252709085342334988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3277145) (lf 5903633724897170210836) (lf 122887)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 8855473082258443518004) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 9298276032309361573990) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 138547391594503) (lf 7969849206241004863510) (lf 2214731791)) (node (lf 31339638464533) (lf 113255335444510) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 9371864826031473524794) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 1022413882771505178) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 107763145932836) (lf 10805780631)) (node (lf 69823216672815) (lf 9371864818334892130348) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938719) (lf 8855446073854818779212) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905641238713) (lf 15235268670) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013854883) (lf 113258758045774) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 963865983809404974) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 1144040757645852756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522847) (lf 8560172032700990390284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1106053) (lf 3457381) (lf 7969732111551181389844) (lf 1106053)) (node (lf 34637904994319) (lf 918828887084204062) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 112156226453558) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484269) (lf 1022439170599796748) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879587985) (lf 136348368306206) (lf 6789122479731647971354) (lf 11879587985)) (node (lf 34638307680295) (lf 1080981565829988382) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1008908577555562554) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859763) (lf 1022425977802244128) (lf 1859763) (lf 1859763))) (node (node (lf 12483518610) (lf 8926216246) (lf 8560172046994641551398) (lf 12483518610)) (node (lf 1450145) (lf 1026915279752085548) (lf 1450145) (lf 1450145)) (node (lf 139653010940110) (lf 1135020364117213262) (lf 139653010940110) (lf 139653010940110)) (node (lf 2056379) (lf 16846028880) (lf 2056379) (lf 2056379))) (node (node (lf 56628003282983) (lf 125353251864660) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167996997) (lf 918833285130797108) (lf 5167996997) (lf 5167996997)) (node (lf 136904835916005) (lf 9298167937122211463254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506479) (lf 6493929531958414721038) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 6789140487533087719438) (lf 155659)) (node (lf 7046832169) (lf 1135024762163740677) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 8265069185507607035956) (lf 44535523106831) (lf 44535523106831)) (node (lf 909421) (lf 1135032458745249882) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3391859) (lf 122055723565076) (lf 11476770955)) (node (lf 1450033) (lf 963869282075574302) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1008923970718318646) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1022408384810631188) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 810743599364210734) (lf 7010555469509138186272) (lf 99516071190675)) (node (lf 11585104751532957909018) (lf 1135039055815114782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389353557) (lf 8412643151291691417676) (lf 8389353557) (lf 8389353557)) (node (lf 1135043461982748852) (lf 936839988602601510) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 52229017165847) (lf 927843786745823290) (lf 8191327250706466537534) (lf 52229017165847)) (node (lf 1630279) (lf 95663149203502) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1008923970718318676) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3482023) (lf 5682272791614206427148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3178833) (lf 7674701296663068655630) (lf 1597587)) (node (lf 12550774955) (lf 1080987064797626464) (lf 12550774955) (lf 12550774955)) (node (lf 122609439662223) (lf 1026919677798596660) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056431) (lf 9298240000213807661152) (lf 2056431) (lf 2056431))) (node (node (lf 43433863667727) (lf 3441021) (lf 8560009908611962896406) (lf 43433863667727)) (node (lf 16174686377) (lf 102260621656094) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 1144046255204073526) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 1022425977131155478) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 7010510435711887654948) (lf 1253401)) (node (lf 2072757) (lf 1008900880973873196) (lf 2072757) (lf 2072757)) (node (lf 53332690034775) (lf 8855401037858544992332) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783959) (lf 1022439173552586808) (lf 17114783959) (lf 17114783959))) (node (node (lf 86441664369572064459407374) (lf 112155823800327) (lf 122059750096976) (lf 86441664369572064459407374)) (node (lf 5973286983) (lf 8265060175009817395246) (lf 5973286983) (lf 5973286983)) (node (lf 134705543946405) (lf 1080987063388209236) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195157) (lf 6125057699778824273932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3440987) (lf 82473304375316) (lf 1171591)) (node (lf 97318390243469) (lf 1135033558861054054) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 9372026952319524274228) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693613) (lf 9372081028500401651824) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 8925921310) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 12416622771) (lf 1135020364117164062) (lf 12416622771) (lf 12416622771)) (node (lf 9076770979996205891734) (lf 963872580610719802) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1022425977399590938) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 6789194543922755797030) (lf 12416393365)) (node (lf 12819325103) (lf 94564040474668) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 8855464088253328293964) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531563521933496) (lf 15235317828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894341157) (lf 1008919572671741957) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 1135002771931217966) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 1135043453861691476) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 118756651761676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3424615) (lf 7231871355800711905300) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 1026915279751708702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906966672) (lf 1080976068271767606) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211047) (lf 1022399588314824718) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 90170288537626) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 123151745499166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930377) (lf 1116994970223067194) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599349) (lf 1130525562998865952) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813717) (lf 123151745204231) (lf 101166881374256) (lf 2214813717)) (node (lf 4765294659) (lf 1144008871808548908) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 9298122896727891165262) (lf 6510338137) (lf 6510338137)) (node (lf 139105000128748) (lf 15235481688) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88859811120685952419553286) (lf 136348368306260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1080962874132054068) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 9298185951520720978006) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 8191029986742780477454) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8560027918612425900046) (lf 548883)) (node (lf 12416524455) (lf 125353251864666) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1008905279020630068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909387) (lf 1135033558256894042) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3539315) (lf 7010456384819777716246) (lf 13624270987)) (node (lf 62125695672337) (lf 1144013269854748702) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587159) (lf 126450683035702) (lf 48934106587159) (lf 48934106587159)) (node (lf 1974385) (lf 1022435872601735188) (lf 1974385) (lf 1974385))) (node (node (lf 98966248267908) (lf 918829990421299246) (lf 7674701306558673305632) (lf 98966248267908)) (node (lf 12819325083) (lf 7527055302971760164908) (lf 12819325083) (lf 12819325083)) (node (lf 1024091) (lf 9371873843126332932172) (lf 1024091) (lf 1024091)) (node (lf 8121147479) (lf 15235072038) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 1008908580038639674) (lf 7969930296323065118788) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 1135002771930923054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1117010363385823316) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 7010438364923710062604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3342673) (lf 8560172033800502018062) (lf 106501)) (node (lf 12550758563) (lf 1144037459580928096) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 1144013269855060020) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859755) (lf 9150666049822886068324) (lf 1859755) (lf 1859755))) (node (node (lf 113811198697611) (lf 3383707) (lf 7969741119849947774998) (lf 113811198697611)) (node (lf 3691421747) (lf 1135009369000722462) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 7600977394952135344186) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085497268139327664) (lf 1044959918186889238) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893719) (lf 98964972421172) (lf 91270471270436) (lf 5972893719)) (node (lf 1564735) (lf 837764094328520748) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 1008918473160212556) (lf 53332690001999) (lf 53332690001999)) (node (lf 13872496543863466164312) (lf 16845832248) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10625756950164884619280) (lf 1026932874152804428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973352521) (lf 927837186387722286) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1035953265466703956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 7231871351402665394188) (lf 3162391) (lf 3162391)))) (node (node (node (lf 139271) (lf 3244383) (lf 8191048004439824875540) (lf 139271)) (node (lf 15906218149) (lf 1135039056419192944) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573265) (lf 102260621656118) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177957) (lf 1022401787203895308) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 8926167070) (lf 114359276273686) (lf 5436219409)) (node (lf 134702591025317) (lf 123151745450014) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 1035930175722389562) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 1130525562596212762) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 7010591501604692099110) (lf 14564139161)) (node (lf 139650796044462) (lf 1135001672419541036) (lf 139650796044462) (lf 139650796044462)) (node (lf 105784551419033653416149022) (lf 9371981929517390020684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121530463204868280) (lf 1022439174492110918) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125905692598437) (lf 1080977169192976462) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107553867) (lf 9371954891426951331886) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243941) (lf 1026938369496268886) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391789) (lf 5903624714399380570126) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3359083) (lf 7231979442191768993812) (lf 1253521)) (node (lf 97318524477583) (lf 95661135872030) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 113255738097718) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 1022405085873045518) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 918828890909671468) (lf 8560145018799807512602) (lf 12013707411)) (node (lf 66524279136297) (lf 136347495645214) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570648) (lf 9371954898024021098554) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566565) (lf 1022408385884373028) (lf 8389566565) (lf 8389566565))) (node (node (lf 221205) (lf 126452897726518) (lf 114361021104176) (lf 221205)) (node (lf 13624729795) (lf 9371954890327439704108) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1035941170838716494) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 15571116136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486285992611741450374) (lf 138547525812308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 837768492375031860) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 9298239994716249522262) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522869) (lf 7010456380421731205134) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 91268994875406) (lf 1597573)) (node (lf 12416589993) (lf 136348368306266) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644899552838074382) (lf 1116991671688134708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 614443) (lf 1135043453861691482) (lf 614443) (lf 614443))) (node (node (lf 5167751181) (lf 3424633) (lf 84672461881366) (lf 5167751181)) (node (lf 11879702701) (lf 6040240158) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254295) (lf 139646433181750) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510795824) (lf 16845537300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517438318590189256710) (lf 963865986829303854) (lf 104464342564896) (lf 84023517438318590189256710)) (node (lf 9224227823600260169882) (lf 7527082324569524437036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402701) (lf 1026932871938080844) (lf 8389402701) (lf 8389402701)) (node (lf 8523800631) (lf 1130525564072607792) (lf 8523800631) (lf 8523800631))) (node (node (lf 52228882915343) (lf 1080966174076698682) (lf 118760409858116) (lf 52228882915343)) (node (lf 7896134315035445444742) (lf 837765194242801710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 125351037190228) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3473751) (lf 114358739402766) (lf 1155205)) (node (lf 26941055082509) (lf 1117018060839911524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8486529193584326639668) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 9372063007504822370404) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927837190414786694) (lf 3506559) (lf 96767089967126) (lf 927837190414786694)) (node (lf 12550824099) (lf 1008918473160097822) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 8265060181606887161914) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 1022405086678351898) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 98964972666932) (lf 7010591500505180471332) (lf 3825475609)) (node (lf 34638576082975) (lf 9371783753541599313964) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332689936415) (lf 1135019264605634636) (lf 53332689936415) (lf 53332689936415)) (node (lf 136905775456473) (lf 999903577525436478) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1026916379263664174) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1144039658134208596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293463) (lf 96766418878476) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3514795) (lf 8191075026037589147668) (lf 335889)) (node (lf 26941189349415) (lf 1144050653250650119) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353741) (lf 1144016568389681206) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484325) (lf 1022421578413490188) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 123154228576286) (lf 127553416003606) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 117653784674334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1144016568389894202) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 1022407286104293408) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 113258757996598) (lf 101166210285606) (lf 6107389979)) (node (lf 12819308721) (lf 8855401020266358947884) (lf 12819308721) (lf 12819308721)) (node (lf 140202699579599) (lf 9372081008709192351820) (lf 140202699579599) (lf 140202699579599)) (node (lf 1007707) (lf 1022435876628267088) (lf 1007707) (lf 1007707))) (node (node (lf 8412526037914533249156) (lf 1135020364855738446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 9372026949020989390894) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642341) (lf 1144031961552732246) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 81373390077966) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3539307) (lf 7305793440084505690132) (lf 1646745)) (node (lf 105015105872015) (lf 963865983540641822) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 123151745450038) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 1022431474152505358) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 94566926204972) (lf 118757591285786) (lf 14161207443)) (node (lf 16711622837) (lf 1135030259721961502) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 9150666026733141884986) (lf 6376087579) (lf 6376087579)) (node (lf 7852564533) (lf 1022439172210409508) (lf 7852564533) (lf 7852564533))) (node (node (lf 270349) (lf 138547391594550) (lf 104465953177656) (lf 270349)) (node (lf 97926090784102505085681668) (lf 9372080991117006307372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 1144027563506221134) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310257855) (lf 6051171644292049518604) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1384489) (lf 1008923973335646294) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 9371783757939645825076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803273) (lf 1026943867054456922) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 6051252710184853962766) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8560009904213916385294) (lf 90119)) (node (lf 3825541157) (lf 1080981567239487574) (lf 3825541157) (lf 3825541157)) (node (lf 1062963875027648652) (lf 9371864822732938641460) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9150634525732254580904) (lf 1035953265466703962) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812062219) (lf 3457393) (lf 114359142055956) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 1116988373152940062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933445) (lf 138546787287094) (lf 5704933445) (lf 5704933445)) (node (lf 16175194287) (lf 1022401787740766228) (lf 16175194287) (lf 16175194287))) (node (node (lf 3556974613) (lf 1116987274514333740) (lf 6789140497428692369440) (lf 3556974613)) (node (lf 1116994424494424216) (lf 1144039658134208542) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389402715) (lf 927853679062138956) (lf 8389402715) (lf 8389402715)) (node (lf 16980549861) (lf 1130507971215212582) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 139646432886791) (lf 107764890763326) (lf 52229017165851)) (node (lf 1026930679425286276) (lf 9150395804158429397038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958062288) (lf 9298276019115222040654) (lf 123709958062288) (lf 123709958062288)) (node (lf 1148555359906676926) (lf 7010429357724455305228) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8560117990604973473806) (lf 1335435)) (node (lf 3959791659) (lf 1026943867054456839) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945487) (lf 9298122882434240004148) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941707) (lf 9371972933313251541088) (lf 1941707) (lf 1941707))) (node (node (lf 918828891447050372) (lf 3375485) (lf 7674566193072293806102) (lf 918828891447050372)) (node (lf 132503030833321) (lf 138546787041310) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215052822) (lf 1135033558256894006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 1022407285433204758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 1035923580733145134) (lf 122056528871456) (lf 963853893275631750)) (node (lf 16980074677) (lf 918828887084285996) (lf 16980074677) (lf 16980074677)) (node (lf 1024085) (lf 1144026463994544204) (lf 1024085) (lf 1024085)) (node (lf 16712130791) (lf 882806688678707256) (lf 16712130791) (lf 16712130791))) (node (node (lf 52231030431759) (lf 927853682350473292) (lf 122059079008326) (lf 52231030431759)) (node (lf 1646665) (lf 7600977388355065577518) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 139646433181780) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260687) (lf 7010483400919983849484) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3293529) (lf 6051207677487115059220) (lf 188423)) (node (lf 11611234469) (lf 1144039658738401380) (lf 11611234469) (lf 11611234469)) (node (lf 101553310987325458780586000) (lf 9150620987438333214772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194605) (lf 9372063008604333998182) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 94566925828126) (lf 8191210135125922136086) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 963883575726948382) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571270) (lf 927843783457488954) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 1022418280818081818) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 8560226089090658467876) (lf 12416393367)) (node (lf 69823216672799) (lf 927836086876094508) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 9298167931624653324364) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905641107641) (lf 16845881406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 8265105211006091182126) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1117024657037197396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 107761535320076) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253511) (lf 3539301) (lf 8560027921910960783380) (lf 1253511)) (node (lf 25841409253391) (lf 94563637493790) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906966728) (lf 1008918473160097846) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 15906480301) (lf 1044959917515800588) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 138547391594526) (lf 7010483408616565243930) (lf 14027071633)) (node (lf 34638307581975) (lf 1117010363385823262) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 1026922976333479994) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 1022431475360464928) (lf 1728691) (lf 1728691))) (node (node (lf 12483518602) (lf 9060433974) (lf 114360350015526) (lf 12483518602)) (node (lf 12416589985) (lf 1080958476085837868) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621446862) (lf 963883575995449422) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2072701) (lf 1022439175700070488) (lf 2072701) (lf 2072701))) (node (node (lf 56628540203047) (lf 125351037140999) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 98961684086836) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659657) (lf 9371954913417183887446) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522863) (lf 7010438366023221690382) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7231862345302922264590) (lf 286731)) (node (lf 7046897705) (lf 1135024762768031830) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784527) (lf 8412643138097551884340) (lf 52232238784527) (lf 52232238784527)) (node (lf 893003) (lf 1144039658134208602) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3424627) (lf 127553281785876) (lf 13624254603)) (node (lf 62125695688749) (lf 98962086723614) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704818709) (lf 1135024762163740726) (lf 5704818709) (lf 5704818709)) (node (lf 17114718415) (lf 1022421578950361108) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 95666437537838) (lf 96767761055776) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 1144046255204073502) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 745557) (lf 8486430127586663841868) (lf 745557) (lf 745557)) (node (lf 2023543) (lf 1022435873809694758) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121423) (lf 102263507550266) (lf 118760007204926) (lf 34636831121423)) (node (lf 56630687948871) (lf 95663551856686) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709555343520) (lf 1026938369496236116) (lf 123709555343520) (lf 123709555343520)) (node (lf 3514795) (lf 5903633720499123699724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3211601) (lf 8191210130727875624974) (lf 1597603)) (node (lf 11745452195) (lf 1117015861816655968) (lf 11745452195) (lf 11745452195)) (node (lf 131406606491791) (lf 1080962874132348980) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958091) (lf 9372081019704308629600) (lf 1958091) (lf 1958091))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 87970996813846) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 1008908577555300382) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1135043453861691446) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 1022435872735952918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910037) (lf 1135002772669693998) (lf 7305658340891777351716) (lf 1677910037)) (node (lf 2072749) (lf 1080958476085542956) (lf 2072749) (lf 2072749)) (node (lf 53332690034767) (lf 9150548943038434689100) (lf 53332690034767) (lf 53332690034767)) (node (lf 16577781975) (lf 1130525564609478712) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 963882479369502796) (lf 122060286967896) (lf 1318945)) (node (lf 5436416069) (lf 8412634127599762243630) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1117015860944044116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227925) (lf 8560027917512914272268) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3473755) (lf 6493947549655459119124) (lf 1237127)) (node (lf 11879686285) (lf 1135033558995271782) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595533) (lf 9372080995515052818484) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389501005) (lf 1022395190134030348) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 9060139038) (lf 107762206408726) (lf 5435957261)) (node (lf 12148170917) (lf 1144027563506122782) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061472918) (lf 102260621869114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 1022431474957811738) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1116991672560844852) (lf 7010555472807673069606) (lf 14563877013)) (node (lf 17114325179) (lf 1008900880974118956) (lf 17114325179) (lf 17114325179)) (node (lf 52232641437727) (lf 9298185946023162839116) (lf 52232641437727) (lf 52232641437727)) (node (lf 1121531563521802424) (lf 16845930564) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88253503491431971867082756) (lf 1008919572671741959) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1144009971320176686) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1144050653250650196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 122055186694156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3457383) (lf 8560081965106489327636) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 1135001672419213342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906933904) (lf 1135019264605519926) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523751535) (lf 1130485979371716622) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 96767358402586) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 125351037190174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 1135009369000984634) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131109) (lf 1044959918857977888) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813709) (lf 123154362794038) (lf 104465416306736) (lf 2214813709)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 9371909873022863589454) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 16846094424) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 136347495596039) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448781) (lf 1135006070465806388) (lf 5436448781) (lf 5436448781)) (node (lf 132506789404841) (lf 9371972927815693402198) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391797) (lf 8559964868217642598414) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 90169483231246) (lf 1138821)) (node (lf 15637749927) (lf 125353386082394) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1026919677798547508) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909355) (lf 1117024657037197402) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3252619) (lf 7305604289999667413014) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 112155286749214) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 131948912263222) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 1022439171136667668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 927837189676056622) (lf 7969849211738563002400) (lf 1237015)) (node (lf 12550824091) (lf 783720898799976492) (lf 12550824091) (lf 12550824091)) (node (lf 6510256205) (lf 963882476215369804) (lf 6510256205) (lf 6510256205)) (node (lf 8121147447) (lf 16845684774) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696870935) (lf 1026922978548154426) (lf 8560226106682844512324) (lf 34636696870935)) (node (lf 127008023060679) (lf 1144009971319881774) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 1135024762163740756) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 7969669056758351577100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3359063) (lf 107761669537806) (lf 172037)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 8412724202890844700724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056395) (lf 9298240002412830916708) (lf 2056395) (lf 2056395))) (node (node (lf 783705509597364358) (lf 3408255) (lf 8560036930209727168534) (lf 783705509597364358)) (node (lf 3959857203) (lf 1144016568389681182) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 918836584202731578) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 10067140630) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 837768495663366196) (lf 6789194542823244169252) (lf 2214797333)) (node (lf 34638576148527) (lf 837764094731173932) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 1026932871938129996) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466164280) (lf 1022425979815510078) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813465) (lf 1035940073407561804) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 963865983540953134) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1080989262411497556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 8560036924712169029644) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204807) (lf 3277151) (lf 84672327663636) (lf 204807)) (node (lf 15906218125) (lf 1144046255673950320) (lf 15906218125) (lf 15906218125)) (node (lf 132505178595473) (lf 1008908577555300406) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980517101) (lf 1022405085738827788) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 9060384798) (lf 8191327228716233981974) (lf 9731956877)) (node (lf 134702591025301) (lf 131948912214046) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 1080966172667183162) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 1044959918455324698) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 102263507337270) (lf 7231952430489609371686) (lf 7969822190145161576596)) (node (lf 1564857) (lf 1144008871808499756) (lf 1564857) (lf 1564857)) (node (lf 123710025162959) (lf 9150666036628746534988) (lf 123710025162959) (lf 123710025162959)) (node (lf 2056315) (lf 1130525565549002822) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 1080977169327194190) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 9371972905825460846638) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 1080981565830021206) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440941) (lf 6051198666989325418510) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3391851) (lf 7969849205141493235732) (lf 1384593)) (node (lf 105015240155279) (lf 837765192095219742) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 1135020364117164086) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 1130491476929937422) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 927836090164428844) (lf 104463939911706) (lf 14161191059)) (node (lf 66524279119897) (lf 138546787336222) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117012018962432152) (lf 8855464078357723643962) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566549) (lf 1022413883442593828) (lf 8389566549) (lf 8389566549))) (node (node (lf 221197) (lf 131950321729590) (lf 118759067680816) (lf 221197)) (node (lf 1613893) (lf 9371981911925203976236) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 1080977167783510094) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544365527102) (lf 5460875833932270125068) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035920284480454790) (lf 139646903238740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 837768492777685044) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 9372026971011221946454) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 7305604285601620901902) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7010555459613533536270) (lf 1138823)) (node (lf 15637815465) (lf 138547391594586) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 1135006070466052148) (lf 114912858300559) (lf 114912858300559)) (node (lf 109412288176133264657432618) (lf 1144050653250650202) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 6051252714582900473878) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 123151745204254) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 1026943867054456886) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192074417) (lf 1022401787874983958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546404981246148614) (lf 95666437832750) (lf 108862389141536) (lf 84023517546404981246148614)) (node (lf 1532085) (lf 810742496564248620) (lf 1532085) (lf 1532085)) (node (lf 794701) (lf 1035940071327039564) (lf 794701) (lf 794701)) (node (lf 7986798679) (lf 11811971120) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431771) (lf 1116994971095728186) (lf 127556503011396) (lf 52231030431771)) (node (lf 8486430125394151096454) (lf 8264979110216524578862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 126450683035732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 8191048000041778364428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3490135) (lf 118756785979406) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1117018059967332359) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843434573) (lf 8855464075059188760628) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 9372081021903331885156) (lf 1941613) (lf 1941613))) (node (node (lf 927837190347636870) (lf 3539327) (lf 7969822184643240591382) (lf 927837190347636870)) (node (lf 12550824083) (lf 1026932871938015262) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 8412634134196832010298) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 1130491477735243802) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 98961684070407) (lf 8560118002699601379364) (lf 5972959257)) (node (lf 69823216705583) (lf 918828887621337132) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701855) (lf 1144026463994593356) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905775456441) (lf 1022439173955239998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11208532131) (lf 1135019265344110668) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1080959575597416494) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 1080990361923141716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 101164465455116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3375461) (lf 87970862596116) (lf 598033)) (node (lf 26941189349391) (lf 1144052852743716988) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556881) (lf 927853678659469366) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 1022425976460066828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 125353251864606) (lf 6051252716781923729434) (lf 10805715085)) (node (lf 34638441930791) (lf 1008923970718318622) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 963872580879171642) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 1022408385615937568) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 8926167094) (lf 7231979452087373643814) (lf 50031738740763)) (node (lf 12819243169) (lf 9298122878036193493036) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621446862) (lf 963883575726997582) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1007675) (lf 1022439175163199568) (lf 1007675) (lf 1007675))) (node (node (lf 8412526040113556504708) (lf 117656670355540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 9298276001523035996206) (lf 13893197963) (lf 13893197963)) (node (lf 66527500738633) (lf 8412724221582542372950) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408175) (lf 5682272792713718054926) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3285391) (lf 7969876226739257507860) (lf 1646761)) (node (lf 131403384938639) (lf 95663551791134) (lf 131403384938639) (lf 131403384938639)) (node (lf 117661905731730) (lf 125351037141046) (lf 117661905731730) (lf 117661905731730)) (node (lf 7449731119) (lf 1130525561790906382) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 1008900883457245228) (lf 122056126218266) (lf 12013756563)) (node (lf 136901614280873) (lf 1144037459110920222) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107586587) (lf 9298239979323086733370) (lf 6107586587) (lf 6107586587)) (node (lf 7852433461) (lf 15235055652) (lf 7852433461) (lf 7852433461))) (node (node (lf 172045) (lf 138546787041287) (lf 107764488110136) (lf 172045)) (node (lf 97926681115941660810297348) (lf 7527082325669036064814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 8412724217184495861838) (lf 123710025179345) (lf 123710025179345)) (node (lf 140203773386943) (lf 6493893502061884063756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288670247) (lf 1026938369496236039) (lf 3288670247) (lf 3288670247)) (node (lf 936861435992506508) (lf 918833285667848244) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803241) (lf 1080987063388209242) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227961) (lf 6493974567954688507918) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p31018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5431686cd0bfa1aac1e4874a924b1b5436689250e9e28a44e981531de5274e51486cd0daa24943a685fd0bfe4ad45218ef3142e18dc31686b11eca4afc0728081240601347ad84351d0610344e94a298d9a1b54492874d0bd617f42ff874f256a290c3168a29148e1ac47b28a3909ca35aa51cd2bf0c6e18b48fa80812406013451c8a011eb610d41c789d2a3eb03847358f650c6e100c1f78d370a1a3472523c5fd0bfe285e95e850d0a324b2450b4a29948e1b3436a89250e9a17ac2fe874f256a290c037806709de13ac0a4814f1d763a748fa8a29089e0e2c7a7848f257b4b0c2838d9c94531d8c2af83a31ee63d6c51484a11ba947d67b28d6b8af637f42868da8948f1d8c95a86cd0daa24943a685ff0bfa383c3a78a43148e141c7134a478ec6291c522862d09de4adc95484650d61285e50b8a15010128a62a185471ad528965128a29010126668e387f6924b4af43a48f6f0bd617f411092b5148618e4316835706c60d841828f471de61ac47918579259247d44928f170506098449149258ec60c1495b876523d64ae44cc833f12494b2623084651a8214446fe52c7867631fa962c4e10f33018c3cc8844a58736746d4851108ba3472960c843112e20c295fcf650c6e010c01e84011e9e39ac1f689b4a57b18b495dc3610d594ae631c862d241e0204026828a8f93225c3e452b7948a291c04052b58daa18b436685f50d5a4ace1b0874ca563037404052af8a1636ea956c8bb251e49fa8f3c1550101059e151836882cb059c01281649c4b13942654a439c1a290c2848e24948738345218a4123ce144c6a752ab8a8e35b28f3c6d50c6e18b4366845d0d621aac201821f0bfa038404084ef036e479a954c2af055a0202953c29f254b1a1c14352a3861e4a8428041cf840a073a924c7630d224922950c80f102a214a94fc7630e561a243c1529d8ebe0cec92c52818e464a0241dc89f10754a6e42e882aa533055410e929781d2020294ac815101d4a4e14e8282a5231fec947c88910dd489630f92251015488e3af833b24454a363af82b906720c2a945c8b3100a1dce3ad87730d820c2a944d1db114d4a1e34d828d050548ae2c9922aa50b1c6433a8770a507036c05c528182320bba93fc38f0b7949f60488162a4f705c40bd9050a4f3113c21a527787ae0ff293ac3c7010149ce3cc80628fff225c3ff480390b2200a938c479094949be2e186068f271e4c3e9526d8cb21aaa935c66f0ee149a634386b0a4cf21ec30f52658d061e02931c687050522a639687808f171e2c45452618f26229c3b4525f846218f23bbc75b0eed497603c807d0375496e3418786a4b31c743ba525781f2058a27ac0f9025513c6278807d09e9133e3b2872d069e1e12264c4cf0db2132292ac67d0eb61c741a28772a4a70f7c1ee8030a4a31f9c927c75b0e3219d43b9524d8b261702925c5970d160e6c39785d0a4930d4c3c15247842e08442d848758b2e166c0fa48518f2621d430f478f8f1e2142922c8ab1095490e0168162a48317542df523f90da22e291ec5990b3600c291dc71b0a9a1dc2916c8a91156220a3eec647245a1a6c3ee88b5110148e633792378eb61dca91ac5950e0e19742d85233a23a48c683d81791f8548be147869c8fcf487c45947df8b26187c43b878b0fbe21ac45b826f0b82104c3bc478d8b26201c405878b0f1a1f7c435887b04de1704208861e8f231e443f347e18fc221b644f886ca45b0894147826aa37746ec30f522b871e1702914c86f111220f2913c779243609aa912c88910f547660ae91d8a4470ae4185522184520ae418947718eb61dc290fc8b5114d487644487e2a4371f8c44488ba824b02fc05e802500ea0492400c2fb00c620043ccc87f0f3148661b7839e81ef010410881bf03b9028e01e824f014503d607b80f50dd1485e01f8705022912ce36d86e7098d12ae25584b30dd1485601f814d0101481e2e183c1240d0dd6029837507ae0e72214c42906ea0e721d2c3a5242a0e8c1d0842106de0ff290ac3bb077a0ff21d2c4290749484e345921187ae18f2903c051240d483e028821501014836079810ea417082c17c520981e60534087520783ee00bc1d05205877a1084237520380a60f040405201a2521a5c89051ff8b2e1d8c39586e8a3fb094c8fc51fb862a05828fcc03d014547ce02891f2a3ef084402881bf03ed47d6028821523e707dc00d8080800f014410981f880030044003800100c60e443ca881f9146207a8f8c7630e4a47b222cc459010147be18981ad100e22ac3e051ed8d220d443c141ab867a02b40d551eb86060c1404051e98eb61c741a38778a3cf163c3a7874b01c60c0c18291e5879602028f1c88f113e20228f0c0f10225477e3ad834123a647243bc51dd80ea13ca8edc8b5100911b63ad82b90e3a0c4c8e4877288cf119c03c846ca38b194c8e251d98eb60cfc33e82290eee472418751bf8b221bf432691bea3af16542d751d58f72225c3d251d38eb60d040ac91d1844e0c3a8e7c3c50e9547360af8312a3971be43288768a39322dc8e3c8ab100d471604e8242a3870adc18551c18a1238428dfc1cd0b4946f63d188a3105946ee4558876a3731bb43278768a36f0ae418851b586de0eec3818386a3671d740af830e917b22d445946038f1e22f21d2c37507491806300807f0c05) (ReplayFast.packedGroup 6 0x488c4a987e9863e2682208c7190cf61d6c1a281e7201644bc20887de8f2f16543cb47a3807a0104195895304b21d6c111822d13420cfc3bc82b7100e22da3cbc7030bea16ba31cd1870b3e45020e3c1c7007a010c31b84050c711d5e17e82dc8c7318e43ab8a1f0a1627c23abc5230b791b7644488648c7326f44d8850d0b7b26ac28889e08a6b011445187a30161118633a85bc8893225c3cb8062838f14d436686d513a628a42ff862d08c21ac449287e9122224742f585d30b3a1d5c37086dd0c721a543988f651de6034c2248749055e02042758149029e3a7401b89751eb60eac4e382a9054607844218007038d271e37a86490b220b740e485a30ed2218c44f88ac92eb3a7401b80d3074200bc1b78f4f075e0a8c421cebb008e3cd409e81f51e2e0b8c100880088933d9436686d5123a3bcc06987310e9e3dbc1da813f0afa112441888971086138426f849112ea0e84016836f1e9e123474e814d022125d624887630c6e18b47ad849b092e3aec7b981470102036c21a85688a6b10244928a290fd21184488862d0d62274c3b186d50d9a0abc95491eb0e9e13ac277853492df25bc73f8e7309820604737496f8312060c75084c11da924766b5891d0e9d259e7768ebf1cee13040ca8ea492c721043dac8a30f6925762778080923b054452349118c5a17ac2e985910c6e0134029843512221d2448e896312b92236455888d0d91258e7b28f5b081a3a0a4aec6df009e014c36a84cd138e3dbc24d8f5a923b013c75d49118c6e01343168053086a013c3b186d50d9a1d3c4888ebb123a0b8c79a491d80a23c5a488c4d31312259c4ba895d0cea151c48884e512c611e41c78e289223141c4b74461924a1fa451489d312221b5436684610e9e1aa48f58f6f1e461b7c36a86390c5a013c026805100a63aec7418f17050a3d6c2668263093624723d6c8a50f59244607180e71e0d11862ce891101c6039c232845708c20e2c68d8f731e9e3bcc73583f10ae228e651c8d349a371d8c2b24a618a0e28e2488c7490d5217fc488808102a6053c779817b1d39290e6cd85231a6928e6288850d1a352446316804d0c720144142804f1e6a3c8c75d8e831e2e0b8c1318910946703b408e45358abe3dcc3b18535142f285c296852f0a6235ba50bca171b0615046f34a178a86151c6b445358ec614d470289f59ae215346e945358ec6268c6ee85351af9268e29b853b1acd1fa651485eb0bfe174c49289d30c5a27d43588a390fd124be49789a31a8e142c6d849a38a061414692492f9c0634f428b8da48fd31b54366874f0c5a18e43ab8763134624bc4df92ad0dbe18dc3b28a330fd20a140fb802f004e00ac521839f02d6159450b87ff8292048a3f4c25b0daa1b343a789bf0ec61a5439880dd04fa020409684eb02a605242b192b31e5e3c747598eed1e26082c06882e3052e0bec3ff87e894671b54366874f0c5a18e43ab8763134624bc4df8a611466037404084eb02a63d5c959d2b30ae23bca959c7631c5e380c2a18de49eaf3d5c2138f729eaf037405e4a61937e2f345e98503178128ce36a86cd0e9e18b431c87570ec6268c49781f91e2e3a0c1318f22942f28cc2688a16948726fc22b808109d6158c1d0843a94671d8c36f86d50aca0e7c73f8eb31daa13447ab819515d22c2c1c78acc937f13bc4c0c465010124be2c8804d00a228845308a4f050a26fc33a8719125e260451981e70a62290c2df52ad8daa1b343a78f4713470cd44d192ad0102054c1b452ad866a039c1b44a398c5a27d435889d3255a268c19a86390c5a28e414380dd23d528e63b1876514724acc682834517454ace19d833717c528e63b1876518b628e465949a38ec61d9453089a306762602956c3571e8d201e455880706152fbe15b82b917dd4aae44f87f8a4531bf4913c89f111e1b223f7c8ab0fdd362644b884296e7228c3d14a178ec6285c7108d890a8237ea50bca172556376a50bc5430a9a35ea4faca29124a274c36a86cd13ea1d3c1828a16948748fc3bc4a178bfe17ac36a86cd0e9e290c35485d30b221d5c36f86370c5a285c15292b90102480c19a8277009e293c26684350cea1c645b992ad1421285e2f586d50d9a1d3c521876506ba4aa400389a3149e24bc4c0833f142d3576947880a94871d8c5308305255127d64fa8a431ab938a638f84a3245216f26aec7631c4237442818e2e9487274c51485ff0ec627d453086a909de02046e880e10ec6388431b84030a1635724faca290d5217ac2ff85d3124a16444e986370c5a27d427784e516e638a4913871b0eae18dc3168765009a014c4d18a4f148610d433a92ad8ef24ab44ee52279ad602040708f079de605f4735479f914a1e7a714ca1125512dce2958b730a86151c5088d6d0102036c21b4b738a5628846ed80810a9a036c21b8d7a93eb28a435485ff13a618dc31689f51c062884783852b0a7614dc6bd8ddb086e13ac06d808093eb28a42f589d313ea38a495a84eb1bca150c38c86750eca33cc146875705520a8c5b98bd3044e0cfc9599226a56b28cc95452b383ce32824fac53113ea3c1a8fac50319b53c1e4e98f730ec6158c27592a89ad7054c523c0e50101290e19d833f05462e5251cc33f172927d628189f4945318b451486ac937f11744df850b13e928a636686d52565285e0f38f0693a7)) (q (ReplayFast.packedGroup 6 0x1706021879700e2006c032806f008200f48c381f31ede0d3c858871d0032048c00b806d016e0cd43ac86490dea1704470890d1196252c33e81e7201628ac44488af0ed128ae1128591007a010c3f1886f04d616fc11e859f1f69238638e801700da019405b833500820ad40e688e120163e44493867d14561ca450181191fc60d6413190b294571bd432485910eb238948cf88b5111622cc364877908e614ac2a88a2a9c4b1bd42c887590da227a480788b5111622cc364877908ea14ac515c53f140638945154f91856a1c7419a803f007a010433a81e720221ca448d81191f22411c1ad8179213d404637a86490b221d64881919f116a222c45986c90ef211cc29585512021467e2c8885f0fda168c16385d305e21d32881c6f50b221d643688919201e22d444588b30d921de423a852b202314fc48d8e251241403e37a86490b22217c3f685a5091e0b2a470c03f007a010446488e103ce41847d6892586b605e488145c18dea192438e801700da019405b83351ede1d6402088ed11de231c481867d03ce402c3b482b50b2222bc4568889113e21bc3fc85c10b7e0ba41c685d30b3e0b14492500d8dea3f5e32487a38eb21da20f2c041007a461c1a790b1003201bc0328123002e01b405b8071003607cc3ac803f00660074021807312e2230449a890f11e223344b986490dea19f411281cd0e32402c0f2919f0d0a256c1cf80ad201e3f8c8088fd706b60d5c09783a90f46200480651c383461de28cfc335225622d445987790a962592858c01900de0194091801700da02dc038801b03e601044988955148a2614475890b14a207340f3900a9edf165c7b7500ba162402c1ad81892205461e154822d04b1455e3928974a25f046444f87f905d544ae2c8885f0fa6168c11f90cd8ba60a34356507d8fe61f6644487d8a0db00f4021845d080d3fde0b98ebc9283252c46589370032005c032801d00e615642ad894302d60e844a0893b02be02b41c78ff69ffb1a1422984389f4b14844b54f7d8452470a7b7c5eb0e4e14127b2c40512293d6e79a81e3051a09aa7abcfab02e643aa7a7c68508a61ac279ac5eb0d021ab278ec769243e4a2a414c88910512fbe32485910df21d6401e8043134a2fbc4988229056e0c2c1e78805116a217c2d083e5080a2702783d261100939ce3ac92510ed12fbe4d2893104520adc185867924491d5e01f80410ead0d761ae85eb149a174c0218797148201bc036803f00822fbc73986871d4a242415191f10d62297c7a78f350cea1c643ad864d0b221bf42d1885f10c6219445a889f1112201443487d70fe63c1c2df81e30506088c11889a1056e3c727a7c06f00da00fc02081cd1e6b254c38282fd05ba1b6c3a7858503753cbe16086e89e3b0c4478bc24302e60b2a789c75f04520cdc1854e6f917e493a5f7c35d0bd629342e980430f2e29042c88e730d0e3a94484864d054647c452f87190cea39bc4a986fd039a168c42f8865116a222440288690fe616fc0f18f0706d20a0c1788231058e2fbc4d04f07869a25f44d08eed844e488a737d1f114be0c7c4d088e71cde477a75fc2c71d67219444487f29d4b00f4020829f04560962739ce7300e201941ae85eb003607d44968a4d008225f4750c1e722693a7611f8e7f90c6227c3eb4e7386ba17ac526892d0cf2174c02187971482164401f80411cfe254c38282fd05ba25f4195831f05661c840f38909134216fc112875f066e39ca73fc35d0bd6293433c85d300861e5c5208591007a01040e6890905520964111822d13421d7c15b897d0e42079c19b8e778b7e39ce6ae830a9cdf152c50f4d478c621ac268dd21d1015291e8f186c89453155c2c6435d86ba010477f835d00861e5c5208f4d0b3e3dd24e9c043233d271e34284530d551e8e3d1803d00823df40658ffc8f4700f402087a292eb1a0c3c14925807e010c836907d0b76420248ec8b5100a0c2a403c03d00821ab431882588f4703140618fa486bb25f41ae86cb00ca006c03887a31462201c52686810a0a1ab415181f2900f27c436580430f2e2904037801900ca007403981c70b72201c52f92650d06156c2ac86ab11ce048c4ed839f141e117408c838f137a0dec86648078e0a254c0218797148201b4038806f00e616e48f9801700ca00740208843125a201c35686ab0552114c48489db073e02ec2084807925a01b4038806f00e616e48f9803d002e019400e80410c621a144ed839f0176104448482a904b11046112864d039a10423d1c35d0e0a254c36580430f2e29042c8806d002e019400d804100e2071c421892d03e6141452681e70e4219e447380b70686247452f875b0a7e1de445d88890fc621bc40385c10f461ab41c689090d0a089432681cd0822276a48ec6830d5a0d643c149118082010c895915b0b3e455a282c6810b950d760e3850514be1c94341874d0d5a0d743c148078cea0a3442182a9125a24241a281e7044a09aa282c80713b61a143558453089e26f45188505143d201e403853b0a9a28c450788a38e5213943a54807900e210e34382a30d59201e33d892d100e25f438e82a90f45201e02187971482019400d80711212201c52687270d0207cc2e5480780e2019400d85b903ea01cc00e8409073e1c64326892d044a005c03680bb0cf61d6c020897d068a079c208878d039a) (ReplayFast.packedGroup 6 0x169629389f689ff01cc038806d00de0aec5f7845d11c1121e0218797120623cc480890b11e21bd42d2422380e601c4036806f03ca210c2f582bb23e20d7402187970fc619441118997128e25c451b8a45044e1be419d8876844701b4038806f108617ac03991f305461a1c35882bb0ba647c443d82830446223c45984ff126a0cec24344ff8dea16443288759039a0adc437912b067622d44b9880511161c6418886c909fe2592459c6f50b2219443ac898512aa294415a8721039a44ac45a8805111646dc36484ff144521ee37a8651108617ac2e982a30d0e1ac48f88759066a21ec447c6f50b22194449b899b134a23444478957039a19d422985a3131a217c2a988b5116647a2447c6f50b22194449b899b134a23444ca81cd0a7e168c94288bd10bd121e32887590dea121c43dc22710de25544a588778cea23aa437c227039a0adc48e912a890f010424389368fc701cc038806d00de079442185eb057647c4752835d11de240c479890b0df223c42d2c33b24a2010c3cb8fd712010aee151868704620d348f9828283cb0d74021879700ca006c03881c703ca0aec38282fd0eae0acc36d81f306561d347b785d30fc60cd48ab88650b4a21bc487833b126121be19f83371309219647888ed066e23ca3f1c75908221694113830b1016222443787e30ff3149c48c47e38fc625c451b87df8b261f7a3f1c5910ed21f7c29389e88fbf19e439088f68ed3149c4af45a58ca21d6401e8043132e244c4ab899b0b221bd411281e70cf21c842df886910d622d4455885f10ee1f8c2d04411920623c447688f30b2619e439081e7045239da15dc1c706ba079402187970822455c15d890d128e24dc4aa86490dea08a42e042bb838e10448ab835d03ca010c3cb86f9057619442d28923132e291411285c1867e28aa2d2c35d038e079420882bb22ae07342d28769122624c419d85c08ed31da43ef45a5838e0d740f284110576243c0e391570b4a1f7a3f1c61f079e0f94202898a8fbf0104243c1cd22810aee8ab81e50eb2010c3cb82bb1246265c4808a450552201c19f867d1e6a174c7be8a371016164c38c888910de16fc0f3897085771be48ab81e5007a019400d804100e2192415d81f31ede121c47689131262249c1548259067619d411188ea890f07942438769866e0d144d2448780ca01c400d81f31ede0ad432485910df207943ac803d0082121a15dc90f22ae079415d85a592ae0cfc4c242bb8c921be48ab81e5007a010415d88650cfa0aa412c822311d607944ab441186ba071c0f2875900861e5c032801b00e20cd43b481f31ede10444868947126e252c2c8864904520ae418581e70e4219e4405878d1112169449d441180ca01c400d81c706ba07943b481f31ede0cd43ac80430f2e1f7c32884111246265c51b82251efa164c0f387210cf2202c3c6888913a216963f1886f0d0a09ac86685be88230d740e381e50ed21f7c15a83350eb207342088913044e0c2c40288b5201e2462208c1c706ba07943b487df039a164400d80170ca21be4032807103e63dbc19a875900da00f400e8041008601cc11287f91efa201445a885f0fa644ac2d282430c5e1a0c34283f101760e7c20289b7134e10444e047f9839a3dbc0208ea113351f7e0328071003607cc7b7833503ca1d6402187970fbe248c4cb8901146e3df4154859303ce1c8433c880b100e22242e9886f0b7d1f7e01e804100861f7c47682a904b218ec2948f648fbf19242c882b50df20194038801b03e63dbc19a81e50eb200f402087f9090f0aec432871d0cfa0aa440382590ba6088c31886b11366117422987df1efa20144058809116a222444f885f10f6223c2d0861f0d920f9424389aa8fbf19f438e899b131626340f383d10fbd26ce33e86490df223ac5f748f783ce16fa3fcc06500e2006c0f98f6f03ca1c9493287f920da16f23fcc649056a0cd43ac8bef04523df4404889f0ff226cc48188c703ce1c8433c878d250223dc2ae88fa936700f402080430552096431d84050a4214a44d94bef8a422652515c67d11d71d6478e48e19316148c4c747938f262012432c6f90eb2010c3cb88ed11e624047be86491e0d16f629385bc8ed314a43b48fa48577010c3cb8a4512160aa44038f350ba62fbc52841e583ca1c1415d875683cb0194038801b03e63dbc020803d230e010c3cb81e522ae23840328071003607cc01e8041008628ac475871d10ca24344a3894b0cfa08941a2859103ce457c8968fb30b3e08f42df8e258fc209aa432c06500e2006c0f9803f007a01044328923146e0d140f3912d1f6641ac11e82c5229e0d848aa48658ca2073415a86f90e3a0194038801b03e601042e0834510ca0b1c16f913490cb16443ac87f30fea222440a8865112a16943648487123123ae020893112aa291452881cd03ce44b41a188ea945700fc01e88ed1216240c1a281e71f6605fc83548e1808200f48c38971126a243c4788649039a0894470823f121e0194038801b03e601042e08261226923863ac87db102a22c48e54769a0da25622e0c041228107960328071003607cc7b780430f2e1cc40f280430f2e01c400d8065008200f48c381f31ede0d3c85883350eb2170449189471202237c51b8225056a079c8e5867d0e3a22bc45688a71112227c45a87e30ff222cc13791c305dd))) (q (q (ReplayFast.packedGroup 6 0x1cac1df83cd0b914b762878c82a5b7060486552d98246133296bc351253d4b5610b81f2a5a707140f952d186fa207403152cf913a1cd4966c837113117ee892911f093642ba2d7c5fb0b5d4b2e04880b6a5931e2c44d52c381f24afe0a38122a57b00b41cf52b9837247aa95ac2210c094ace37785d70e6d21c61ea847910d621c4922929b107e140420e8195095108be1438289045e07da956c14d021d203e1a0880f061d4a9e0e68a328fd7024405f42978f361fac14b51cd8c964732951c44d0b153df67be91b0a517024405c5283811202e293fc44d07ae10c2933c7250f01499634888a8a4c30d4492dc6910f0d49660af90fca4a31cb4823524781ba02f2920c68f115148ee26b91aea443198c3b6521f81ce06ea90dc68f0ab61e0290cc66308054836383865d0ed94826804818b1fe1481e0d78368a3f71c043a651ef843e18128f6c0f90245478e37884d90e690a663cd87eb053111f626484c708fa048a8f0c7010ed9474610f87030c0947361bd85a0a397135c39a51c384520c4a8dcc725233f1a3c3c0518781b602f28c2c225110d10ce31784329f4b1c1c3b64f7da30a1ccc8d74e6f86de0e82400c13d100138a626a873494671bf48cf441190ca10423c6c67f0f1926fe3af92a292df1d7c8f74967809a3e9248ec595123922d62c98e28915725bc4b348a588c626fa3eec28f0fb9227e1a18e6e8b5f16542d7489d8e3e49fa1d2c0530749225e3af91cc88db0cec236482b8b2620aa44ac75f1ef9224e0238a3288c3164c23048918cb6461a43dc72910f522263af91d0839f00e40e74125809e049243fc337244121e63ad9258822b00f408a4869811647ea2d0c5910b41074601c81d086fb00ec1be437f80760dfa04fc035013d047e023811e823b011c08e411b808e046a085c037021502be02280ae8163011405841eb809207aa0f4c04903d10e0601d838083db01240f6439380960e4a1cac04b07290e4602583908eeb1d6c3ba45bf8b2616fa3eac8ab0fa92186455886090bb22d443c4837916a21a2419c8b5106d206e43f881a8f9f21fc3e747a790fe1e9a411c87f1065206643f8822902b225c40c47cd912e1f323dcc8970f711ebe44b87ae8ffb20543fe47f5902a1fd23edc8150fb51f1640a87c4907f217441f47c390ba1f0a443c88924cd218e444888690b7227c44e47f1913e1fc242cc89f10c5204e409885a903b204c40e48499026212241ac8131069209e40988269023216440847eb90b21faa3e8c8590fa11f2e42c87ca902f229440b46c9912a1b22445c8930d9121f644886c890f3222c364461f90fa187a3cec8790c3d018e3ce80628f371e6c03147958f2a018a407c80f102a22fc3bc484b8cda164c920430f8a960d040af830d0d8e1d6c187861d0d82185c3bc88b71156212c280430b8ebe0c2a189c75f06250c363af830c86231d7c18851b78eb246e23bcc75b0ef114063ae85008b4716442d14f07809a3c1a3ffc04f0ffd455e3b1915692eb1d8c4ba47578e0a1d5a8dac04d250514162cb850490ef113c43b42bb8cb20aea836c65920d9071e3b081c6a2bf08ac953514f8ec6496a89ac76324c922a63b188a881470384051512b8b2a491a881c053243113d602784f4a19b19ec91d442980a610a2859c03f241142c610b9206a13f00fc906506b811647f2823c76323d907ce02881f283eb01440fa41f780a207da0fdc05103f50e8602983a0873f014c1cf439d80a60e721d1c05307451e163b187848f071d8c3c147878ec61e1a3c0c7630f011e263b1878883f301440fc41db8082076a18ec7650639029e01e80a6814b00f40524113807e044a088c03f0221043e01f810e8177013405d40bf809a02fa2e8c5970ba1404601f91e0824f013c093412b809e04aa094c04f025102f602680bc816f013405b40b9809a02e2054c03d0151048e0278122a01f00fc08a45b18b2a16c22dac5950b69173e2cb85ce8b9b165c2e645cb8b2e172a2e4c5970b91076602081d883c301040f041dd808207720efc04103bd0e1602183848707010c1c1438980860e221c3c043070d0e2e021838aa0171d648e545b38b2a16ca2dbc5950b6d1db63b0876c883f013420f4e778eb239da3cbc6550f2d3a9632d8ea490eb014443a4fe3808646d27ebc34f02c93ed668d826e9f670f5c2014fa5816e024c04ac0950c793e460f385db22d13d967c7904502e6424223dc47b08fa00c223fc02508fd20ae33a85be8c071d6c33d84190ef2180c415441f81ba107c7834f1d8d9e1b5c3a54f07812a02e2750c04d00a20a1273bc75d0ebe33ba737c67d0aa602b48f4921b04dd28ae38185f50e95274632681cd047d26ce4d9853f0a622bda4d9ce030a962bf24aec053099124762cd863503ba09623aad03304c6458a2d7c703239e16ba3a9c7530d961d5247bc4ed12b922ce1ae8d250a1e34f2447c149028e1d3a43dc4eb099921de34283d7086d21be27584c8900b05ec0be8f8889ff3fcc7bd81731fa9121e00f802102c50d7629285131b490aee342844f0d61088e34284570d610796039807100da01bc0f282a30d0e1ac442185eb057647c4752835d00861e5c11187050eae0acc24384ff132e25c451b8a45044e0cec911880f102a39ba27fc65123e21d6427f82270b4a2014911831102ba2592402c6f50eb23c1a3f1c15d1445) (ReplayFast.packedGroup 6 0x40a416a9016898b0154024901d275640a439989ef12a212341629037202e16b41c344bd809640ec024901d0b8a1b2c3828fe30e06505481b9017091a167c4f34429809640ec024901d2162410c02a8149077e049c27b80f10e0a3f8c3a387031fba40dc81480f7202e0b142cf894880ab012480e804b20763a0c7408055029212dc1df8127005a03f42e383a080ab3a04741804b2076015480481450f8e131407e8122836b12f426286e880ab012480e804b20763a0c74087c7097a131437480fd038a01540fb807b02450156025903b098241047408e83098a03f4248903f0852012480e839b0b864814975904300aa1ccc95f902880ab015402b805914ba137c4ec8d890aa606d23e3c049203a012c81d89ff0b8e507a0dac7c70369507e7408e83283b03f409549ffa07e012480e804b207639bc81b941d23ee42c480b85b52086167c4f389ff09aa28faa0ed0b1283a051c3a9541d824e42c40158753283708540fb538f81e2050c09352058b86171c3a5442980924074025903b1d063a042b5857d0aea40f482083bd08424e3c2608429074600b401785c30b8a049c03d807503e6481423486590d5a09c4a045419837e0762a0bc0e123f150560ee80f70436172a96ac5d125aa1722a09c5b70436475aa08c14f213d4eee37793baa81f1c949f3540d81c203a42004b17962e2ef40e68b80a817036496554098d4e1a8431e540788f21402a02c34f229d0d9e35983670ea5500e8f580810bfe1d4aa00c12309914ffe38e9236a7fb0f5c22792eca7f71a042f586aaa7f31a0c9f353f7a5ce1dc235ad2a90d671ad431086b2a7eb196422e86aa913b164c44e53f38ab61e1a9f8c39b26924fac26885d10ffe085c01581f2a59f19c42c985db259d4fbe0a38128a7db22bc4318698a7d70e6c39784c6a7d3177439a52138b2e484a9f3c34f0f054f960af909ca7c74a5445f9236a7c34ee42d147ef8fde226a9efd2370c2e0c2a242c7f110b6489c16484850e714f7639b93db90b622129ecc6570ed94f5e2f186810d554f56273858ca7a71a0c45453d18ab24baa9e7c88710f94f362ad92eaa797156c8dc51cf87160f1c8e753c9843607829e3c3c707091ae60af81192139129635d86b70d721bac955883b05d6129417884d30e9d4f163378645088a1a629e1c22706154f062e9828d0d3549de2269276a77f14545dc53b7a76e22ea430c86111054ef62ee85a327721cda9ddc5dd0b412e1e37686f9170d4ee6430889aa76f218c34d53b58df21e8a9d9c33b171921ce3ef81e70ffb21cc3fe82eea5a717cc96985d0a6f300ac012812126f14d9e1d0839d06ea4d9a07ec0fd01f61ba299dc08901ae47e4052938b016e0f5c349933aa76303b40854407880e189c1ff53af829604429d6c5bb03d54eae0a38215060d48461c383830cbe48429d4c6290c76100a3cfc79f102e027c1c0823b0b3a07829d3c6550c0d209e38585b68873209c3df4433886610e29d2c07509f1004e08d801303d14e8e310862f08054cee333933aa3631a5c8d84535810e14d21fcc0f90ffd0fce1f983f90c794e861038039008e04cc939539f87ee038c01480a4a73b13f40cc8a9c862f03fc045831702d14e6e947887c8b5716ac1c3539981fe1ba29cbc21103e54e5625b8126a72703cc08853918e920c1a9c7c42109820e729c6c08b01494e2e04480d701711dce45e91db0ee51af635e86c5271348dc9c3d1c906154e169299366a4eb010c93a5383a4e6018c3dd8827023e00541c8538188f211d46d2537f90ba22629bec0870161418e01b803b0072418a7b0c3b51ec14dee32886f70f454de623d84ca9cdf0eec737537790b622e29bac24d03b54dce0a7900ea6e3054c279807903754dbe06f80a8a6db0514094536b81b202f29b4c7ad0f6d4d9e345863ca6cb022c0b1536381ae02a29b0c19520014d7e08482c8a6bb0c7415f812aa6b7164c41f524986a608c492486db06394d6623a9322a6af08c418e53558e221dd29a9c7010e954d4607c8126a69f0ad4175534d844a09b29a5c07502214d26345872f073617229a3c3cd0c154d160e686fd0b4521e61a38878a6871874189534186921dd299fc3490cfa1dda99ec33d0452225a99dc22b0c794ce60e682c6a66f1a441a98788a66b0f5433f841ca667079c9405331a4a618f2997c7fd0d911e4605683d104de1e4430f532d8fce1dd2995c3d725db1a2c97653298cbe1c2c8eb45cf8e06173a993c7250f094bde34892f6a64b1c94990532382321354252530b85724c2a990c70505fa1d3a98fc119071e12a298ec72f0b954c6e390931983ce1f7c948d29105d14c5e19c8d00a30b19fc8c25315844e4a32136c0ad0cfe09b2989c6ed0dee371a988c2b925014c3e03f807b09f54c3641f84a4a6170ad45fd5271823249c2984c1190e4649c2983c3d5015a19fc20c530585720c32981c14902514c0603b807b03754bfe03a8470a5fb056418652fb862a059297cc14502454bde1a8878883af075c97ac6610b6d4bce03a84faa5e3197c1c340bf812602fa977c08d23f1173e39385cea5db0e6c21852eb8e561a243c052e98dfe489a972c2fd0e99128e1c684a28b9f17942e485cf0c421a3489592e503e54b9e3f387a2a5cb06fc2d852e386de0e72970c7a325120c3296ed2dd192d222e0569028907f20fc44552df8d12)) (q (ReplayFast.packedGroup 6 0x534e1978844a9a319246d8864d065e2d3aa67d20d1b511836306861127115336056867f0692154c3bc88bb243a20a4137861d0839532e1e684faa3cf08748f354c9911a1fdc17454c781c602a29c1c3c909ed0bee044938b023f1a4c05b40058e660bea001c04b09364e0c00280030f76047aa62c047026a1122a61c7030b61479606d80bb23ca025213fc23304fe0252a60c5c3073d52fe06e8427251552f63138436a9771a4c21a45738ae6103c22354b982821122a5bc0e1292952d606d92caa96746f422354b180460e1a074c14f2906044204cc21f01d1025e04c80970c794e5e0df9396a95f037423454ad8d0a0f5ca55c6590c79266651382c885df0ae4177899906150b5616a837ca9531cb44ba54a78cb20f5c43b827384e6259e06d8966a94b1c0491054a38da21b643a7546f877a0e7a6b7cd6f15d62b3c2a08af89adf51bc6b785491bb951be2a785451af94e96a1780ef28dd0a2603c93a485030a243188280a943164c3368850a91f31dc2ad8ca0908b2114a47549f8bd61d4aa46d48d07f94bc6978840287ff0ffc201865f0979380e4228e02a93b16642ca8386a937036494552a585464a92a4cc8451b49525e06f9495811647e2422c5091089523ea478d9b1c07149c70152cf8e3e135496752758cb2087c354927507f9524e32193b4a9231bb49fb4a398a5228e2a47c5210a363692a46c66723f2101a45ac38f0baa22d2422c5150a1e36c226fd273108a137aa45c4331cde51741ba868b086d0dc61c1945d06e210c29ccc101273152262b784fd0aa9521e0de81e8a90b0fcc0525483804200640a783c9010152061df8080a8ff021ca18547d81b2510aa3dc19b286151e61de8423073951de216938aa8eb0f842235473884e037405c547188720e52a37d1d5023551b60a98820a8d700948fc42d585aa13729c8c155272151a62e181f6a8cf0ef4210839ca8cb0f1c1c3546387820e82a30c0df0149517e06f91f8a8bb0dbc1dd8382a8b70f1427954598d224a7ca0d8282a8571cb42ae942aa8af088404054558266083c08d82fb28a7200c3de54518bea1954356544f877e0e72a26c08901ae0292a25c36d09420e42a24c21b2405511e3478786a88b0f242c284f8a88700640108080838307041605441802e007c040543f81ea0442a1ec3ab0816111aa1dc88d10d6493290bc10f242e03d2a1cc7290e4e0e82a1bc04b06da4b42a1ac2210c0d50ce16890b2811b0234047863ca6a312d49a845ab878e16aaa0cc269015d08461089418a8631034058542f832a4df21c9c36d0b760e4a9a8c14926a150b606b91f8904300f406f8080902f0df440b8820a8571a3c3c452418dda1e8a521c55d248122ce4598a4294c319544e34a43925e290c28c851d1a3122ce530892e84f322cc29385150a523462139c27304f218f2a14c49b0239509e03d807d0b8618222d4c5a901ed0126024879b8f36200c17c542588563c1a8eec07923b9001640c9273000a0e42a11c46f08d2508632c8404a3cb024c13980ba81d303a48f245759ed215d47b8541f812248f273ec0c51cf936d62ed8db4988304bc076811a987f16542cb8c3d1882176c61f5415827e04dc74a4d9181ae022405b4143828603c40884c479b22311a730c0cb01a639829d5c7bb02394e5635492b4a4df3a4424d8e84a40b05c476950438816125c6af4eb18c5618cc21e84311d623ab420584971ace13f474f4dc18296403a6dccdb90baa370280bc1350932258e08e896309b93a0e07981129b2317546254a5d818649ca51fd09f00ce0dfa513d1db0fd927fe01280a493eb3b1c76082c51d0d27ce098811c93df012c0238eac93cf034414c49d98b2a165c6c885d71b1d254636b86e30b2e166426684cb08420e7a4a4cf751eda1ccc799493f8af615e47ae491d8b2a166c10d81dc91873d342468f6c9037109c9c547c780da01dc07180e912391e667b68f630afa3bc21bfc03f06fd1d1e0a6900e8e8b018c40e8380861b22dc8e3830c8b8f05ec0be8e50885305c421445c583ee0a0a2d6c5fd0d55169e3b78a1713e913167aa8f6709363ac2214ced702f605f474c8e6706ff03cc045923c85b701f403d860485af19bc38892368013011c0048ff0828f1e6426e40598f36200c90540578c4218a4143405582924e52005c3bf09ed002602a804b2076051c25b903f08520b5c7ee8009206e3f8c1b784bd0e16169c262904280130b5c7ee8429009640ec0a384b7207e1304820849100aa012480e848d1186002449f800b06fe167407b90170b3e0b1482190290e8a4eaa005c04f0aea15cc804903d028a039c040920f042240a4162901680131234248800b0012015c02c82c30e12042c4f987b10f66206c424837d0a3a137216bc429009640ec0a384b7207e0154024901d20220b6c16b87050e16405c81484bd206e16b4821821724dd16b6399859f147d12f61b783868853012c81d8147096e40fc260904109220154024901d00fe0e5c1e083bd077647dc0fb9043207a40dc80b802b0ae6167c1bf848d1fba40449d7870b0b1a289a1bfc00b00ae016426e837f05ab206c4224147828e01f40944147885240fc025903b00924074858904305aa049c0a181471fba40a43a98733091627ba16ac055009640ec016802b01e20e847ee84bd098a1c2c1c39037091a27bc4f387330b3e) (ReplayFast.packedGroup 6 0x57160f3956eab870ce415c875f08ee057c42685010c33187430c8a47112d213619c82b902be2132935c71124d557062ee9100ab7f165c3008f74ab7b190414793451cff39fc4e8546181165182addc109056e56e60e693451d660b2aadbc349246d56d62928cbcab671a14227847b097a0ff2186c67b02b20d042a9830d0ef1289e15b8227039a0c4451382caa4d30a8c9345389867e19f41149388ab63025c0b045e182b20d0418692368bbf18ec14342f78eb6164c33a93ce852f0adc11387110eb6164432681cd10fa1b2436e87d90fea4a549a289d104860b1c18585e10bbe033417b833f052d56be18895ada3b6217aaaec15f0ebe4cf442688092aba1402ad5c8b7238e4f0aad4c5e30d59569e33f83d110a1221e1ea8886ab4b1e0c3c2868f0ac1568e2eb93448b83089c32885c095bf150c56f405984160162ad0c33d29c5567e06c80b8ab3b1c1c2d8559b813a3ef2accd4c72a761ac2acbc22729f9074eaa781d2859f0b3c374510daae2202285dc39b0e5e1a2c96a501fa21a42ec0c4901eab2b19f4a7255938bc64d22ac8c5511ba52fe65fc8c2b0572563e23b95878eb6561a362c75f238e1b12ac6c67d246d11ee227847b1f65562e337864329c94eee2ee93bb09121cd230dc8090c35561e30986c9244e4a5430dc8b927bd184e30d86129b07561c6c185530a9635c26c1ce050a92360aac4cc2b1876151c606558795fe2bb42a38acaa4bf1a1c92f409f810a030c04f54f78d0e53daa53d4a7057540fe892903f031243625adc4d516b5561651394de8d8b1b144464fb38cb2113c7d95583889e0f5c200558187860e2aab0d4cb079a5582abfc6890b9155f61e2838aaa9f010c02085b683a7074caa7543b871e50eaabdc7350912168223dd42d086906d6029847b036a040a362c61b0d8a0c2aabcc07d08d5504e3819412a1a31754868557782122552abac7270b91221e33f8886aad7014402985d08f9f55ac49141e983d21f3c3dd55738e5a156499b55718e2e0ad4242556f8cda176c38985beaadb4a2c143556b8cc216caab4c5db0e261cdaab3c65f0b6555260af9548aab3164caac49ff80ea27fa07ac0f502253cbe016802f1e5d38a63788e28aa5f1bc4a9755578de2555aab2c025022138a638a8e28aac701f4ab0c07b0c15557e32381cd0bba4ef42d186c11d7d21864308698aabb1864913555b82ba2be2aacc71f244d555e2c987132a2d5556344872b0b9521363af884d10a6489c94a861b062512163788484937f057c4df5553871e21c444e5551880e0eec1ff554f904e553c2d8554d80525532aa7c3c707055536016816a8a0b1cbc282554b813a194c120554988ee15241ea8500aa8f079ca8e4e379c9638dc2eb8e40aa8b1774722554396162a9c0f38a88aa830fd41fd863caa7f0d4c9ab53bd8c824ef2a9ec85d10bd54ee07080a8aa73188431783fcaa6f0f141c350598cc649da827d04f02f64162a9ac6730d3554ce39385ca83a7074c01852438052490aa98c063106a111a2e7c7030bca173c2d885b507760dbc32f8382a0b3413c0ba90e2a09f413c0b89058aa5f1c5426a8738aa5b01fc27b552b81c6525241bc837110154a614182810d264a2aa93c5db1c6554960848c4caa470a0c8da828a896712cca90c7ff09a1547e15e94f306395476389866d0bb616fc9668736aa37191c12055198cee0e3c438924caa2f1d7423b888ca59f1bc496754138b6e504c0ec5515a51e4932a89c08b014d5446154950f8cb61ac2a86c2290572542e0f382e904d6542690e87faaa0f322419c8adaaa0b0cec1a08a98a7831a3414193c10b95540e2e9869aaa030ae40af8479148e4c12932c55924c953fe32486f50b45116622f8458a9fb1e8c944928c9c4b079c71294e0a76f19bc32082d70bba4edaa7dc7250f054a460f3929129f3175c3ef54d1914e185ca684f5b9eb63dbaa7bc22b0cb618f235fc54b02be1ddc3ba86170c2a1afc4df47e78f461f9c43c54f58dfa1774a6c54f3804e00ac0b154f18c4253be3658782a9db192c3268b3ea7bb4f7434d53b98c9a1bf42ee94d927724d12a75c34529b253a69bb82d6a9cf0894147900b13a21f6c45854e5a5ce48da4c0c4631301538e9da9289112953862ea87dea9bf0adc97e53c3856e4f0a6dac5dd1b69536617987170e6d1e4633f8790a877164ca1d53858b2e4e12a48c64329b1000e1d6800285ab0ec416a5437875250da969c6db25a521c62a48870a6471c8c99153e38e3a4f8a002c141000915ce1da8572a74b06549d2547b819251ea9bcc711292121ce03793788d7b1c8443946138c261af29acc72326b1203e2a5880e8fbb19cc3ee54db8d12536a9ffc66f27fd51fe064947ea8630324a18439387660e4aa14c13528514eb610193aca5671c4c95954c187825302a22c153288953760a79392a72308849c85469842e51a23e3c6230f8d4eee32093ba913b19dc44e53d78caa4f5a9bac21926e920ae38c882a912704bc44944618e32118243fc75f10fd04560a5811485f7035c17d542d811250b2971c14b272500260228008897b0eec25e41d78e16075a312c3bb25c5071e31281c6a2070eec88153e386764f8c91154db8e564b52a6cd2e727fd5356a6a8db2a60f152498354d78e4a44d2a68d1db06153e9631f94d11b52534c5a786511f4a36c2a6ac71d18f9)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2224ac6f309291f2e2ed889c83a31f443e581eb25660742420c71705724e2417b832f065a210437786f3182e2c7c5c0822727c619bc33a8c1b2ade3062420c71706760ae4ac3832d065e0bdc4208b1f1826089c77693e3252a19bc45f8c1b253a14c46088c1490830cb4197833b05721c5c30d885b0fe24e2417b82f329b20b1c2e981c9108248d419d884716a253d45a948478c2607346db48418392195c186959d162d125638b833b0572561c30d885b25561fc49c482f705e6536416482c70e720bac174820301da04bc1dc8495037a137442388410fa21ed40f5811d0cea1782608c657065a0cec58f8c131dda11e494a8c11117e4d3c7a78557051a0d949518e2317fd4d3e604918d182549b694a88bf253944f61cd84d0a1eb1a149364a818cb6210a17bc2f7052f146c14b430d8cae210a17bc6f1227a0cec38b82b915020c3417b832b2b1e2dac70c8dfd844e43d217bca810de20cec38b82b92b1e1bc489e82f718650c36540850f0e2e1bc489e830d08a60ae46fe938917994d3619d93051dda05745b5430d8a1e0ae46bd830d15ed475e22e82789817143c6194a81865e0cb45408c0aa31b19ec2a3877898170cec6058809252a1fc445f8c3705ae303e2878c2e98170cec9828eed02ba0bdc5904a81865a0cbc32b8c0b1e9e0d641b2920d0cae0cec34284530b1e2a049b995992465302e197832d0676302c9828eed02ba05645354c0ba41a1bc438b82b90ebe20243f88c37181e1644913847718160c345474c0f985a5774607513d8e2e1b22886c67b0a9a1de261bc6f1057230da711c2271c463bb2364c2b9067618343d186c912d943d633793e29e7301dc03a83069c471e4caa54e038cb249a2530c5892706162a2e6c45d0d6516c66ed8bcd184a16442c98e0d1c2a195438585e314c216c434091d7272e18942e64dff8b264e6c3ef4dfda4d219642928d3c9bbf17b43978681072e17226e9c45d0b1535fe151835498570a3c9a6486b852e21aa5c2c2f3269d074e32a870b03a52666114809d051e0c2c3c9951a92db1834a7246c9914e185c8ed9222852f0a5c3648999069e25b23eec5db03ce1f72540c3d72b65266614b86c912da0d44701832d2bae0ae414b83350de22a0461582f30212266444a4a81852e0cd43788b9f15022e1415c82f302122664a6f4c9f82b24b82364ce0306461b22615c50f185530e60ae8aec986f0bcc9af4c2584520ae438b86f108ea489c404830a981b1a14a534bf98de24eea445c2f311152f4632d86ac96e31a04ad44b6f8a8a570a5b1c66f29212d6e3f882c68f230d0c2c98790852f0a5c1918e02964701d41584acb82a206ea4e7c043007a101214bc86b1c06483414b49cd85e6551a14bc50f139e273414b95d70e6238146fe929f0bba18040b28aed0672056487a49cf852e37fa4e6c6c910d7143c64846c98e22575c70186f106760cb417b8bf88c2756ac16b455f821256e217bc2f306760ae4388875f0c36184cab842979c06195c14b89750d961db214bc96d1c06575c37882971c064834aeb833b05721c44701832f0abe195c19686f110d60bdc4e788430ba63cf423b95c70d922bea17bcc39185630dc6018b2308ee19341e9822705ed21aeaeb833b0e221cc4701832f0abe195c196886b05e6273c151868710860aec35893c9139a116c23b94351bfa2d8c0e6913c90d70ae4388876f065a1bc461c8c2b159630dcaab82bb10d60a8ca7c8b849693175c32695b89633089c9f149cf85e60ae44e78e2316de2f449e18a9183ce202495582e8939f0bcc15c875f0b22273c88693c2939f2dc49488b188abf4a7c2af896d8a1e38124b4c109144d157e70195d70de2157c14bcc9108ee0cb45f5896912da1a54906832f193e0a5c596455f9c0648345488c0d1c064a7c2af95d706760ae43888681065a1d7c3788b5b2bb6489c40489cf27862d24227832f0a162d0a5a4cc0d1c06195ca8886ab0ba62d224e7c9cf0a160a8c15d8c02981b11dc23a8dd29693575c19d8b5b05e60ae43888b492bb52d6e39884f10b223ce426a8dde96931d7c3789517244e226c404873b27862d6a4e7c73109e21c446128c2b170a572c2a1867d11721de22afc73109e2575c19d87110de2157c2d3918d09aa374caee8d68939b1c4434a95d70de2576caee89cd139e2d22565c33b0572562460695c918552a46a64872f2bae0cec15c87110d02380c94f8597065a1d7c3b086f115964d241cd85e30ba24b540f181c3295a2a42364c75f0b222174364885f252a47349e18b42969335fc14b8b48abbb0cec15c85472b91576eaeb82b90e22380c196875f0de230ac6fe82f30b225736084885d2b99532670186570d020a8c35895a90e5e575c19d82b90e224a7c196875f0de22b2c1cd844f0ba2078c548cf3d2b8e2a4457d82f30b2211dca644f3d8a4a34d2565c33b057215946c18f3d159611dc576830d1ae12b2e19d82b90ebe1b24913929511721de430b867b06262b2c0af8d70abb31b2c9ec55d78a1e3392ab7c6550bc6210aab4c8af115a4a3c42d9568a4db113c9365515aa2a20f2ab4d56905be55baaeac8432ba70a0410b822eab531954ad455d1879611a2ae5c6f12b951e460f38790ab9f089c9bd9289061557363f682c8ab9711d426a8f39244d572623b867b0ef21b1445b55c78a96570a3f0c7e104dd) (ReplayFast.packedGroup 6 0x5332187d3f103a21c241878aa7061e4fc40e887750a1a2a72187d3f10e2236ec1a0830f265a4032187c341061e4d549f8430f916e471c18793f103a21c2464d4775aa2a36ec324831f0dd61dd455587e718a51dd69f895151b761c4480688a7117a54143ba55158e124fc418f8cdb03a2321aa7ac70904f153be290851b0ad652663849498a6ef1c44935937705d553361c694cca9b30c7c55a54c98a36148456c547b89a6163aa2bc5270a52348a443c229110d2dbe3918b6ea86b1b443659521098d488ea8a84a8948f1d6c15c8a4724454fc69f88705286a368a360c15929ca1b0497054358a4e50d2a28c5d5161150d69f887050e1238729f8c7050e12143c28a8dcc8eef19bc3bb530d8ebe0ae408c872326194fa638f9552a6b317548cb46c98e3a1b226ddcdbb0e164d6428a8d9ca7b71b2c82353d386a225d29e4c51910d54eee34593f0a6ff1a443c153598a4e36ee384870b1b76143c7064bf9917622e436e885b17f111b6113846c9b7336dc6e385d71b7d36d66da8db8a69f21342804e3b8bb6175471d45af8e061a0c39285ae97f31c445fc534d88624a661df83a08b5f19542fa9451145616bc35592990e994d16048816aa6870f2ca2b4ce9a082062486d4cd599d233523b8c7110ee133a62878ce88f9b145467442718426070c13881f2883b20a420e40138f721f340095331810a02ba982c24f296d4bf609481230e5203f2979d17720e212348b8529d8296427a93ac2bf0639042e3d8810aa4bf0f5c22783fca44b009403a810e9f6f175c0f38fb696b72d6c45647f58cb21fd28e6d2350422172a35fc3410d7d44f632695a2a21b1654adf505d8eca497a7b5c2352a3d15ce0648572800b083c0024f31810e51ea439c06710e53afe38d910c9c531964ac14def8df647326eac64d2689012601c8048989b19349a281cd1d7d30f62eb8e38900b201482e817f1f512a4615c8a911e2530de11492251e2530b632a85e3072f1cbc34093490d5a1aac2e482af072e11a2614c6590d06117491086b106b253ba612c72b2afd302e22e8403080e4e8c1ec946527e92e0e15d85608feb117435844a3878a13da240c6590d5649d435842978b620a5c3af82b90e2e1fd424084a305e62236292850f18011fbe2928c068947135423a86f10e62128a14bc5b10fea1bc438b873105721d7c240847509aa0a5c17984a3aa5e226c4468f311ed60554a968306852f149c2d88c0b0902135423a82970b621bc438b82b90ebe483491086cb208e1fbc19b8f130d8a202441c889b2ab2489c71485910ba6128c61e47ef8a1e2e0a240c5270b621fd43f792f7241a0bcc2d887f50de21c5c6148591184a120494e4c298a1e3752612c2b90ebe57323f7c50f18450a5e14b8c2909aa1fbc293913c8fdf30a426a87ef241a30a426a84750b621bc40e8871705721d7c6168c4d0b2212546128b88985316c43fa81d118521bc438b82b90ebe149c61b87ef1bf61fb4240920d10ba16446f7513d8b6207443f78c4e9d6f0cb413c45b18a4e0a5c3fa832d25ee16c42958eb70a1e2bda2d8c7f5065a4bdc23a92f30de21d7c97592610a1e44f45e683370b61383e2e98e0ea5ef143c6ed52f383a20cb4976c50f1c413ade26a84750fea1bc438b82b90ebe046475b52cd8232432a75bd359107222347b593031d6d4a7623a84770fea1fbc61151c9838607ea612c3371849383e34193f489471cac975957f0a56128a616d20d065a310a578c65d2a9d29fe2f185b2939b122484147938f264712454c07925e522862ee82eb27b64a723fac7f51142388c14b48a1852e143c3fa872d0de21cc4184855925ee1e1445492eb14860cd433581650a4e47241968e0f139a48340ac88a1185a1804ae049cd94fe2bc44e68a8e9c1f30bc57988a1ab0a30da3fac1d10a1e149c7108e0f03a21bc41968c35186e1fb43fa91db11423c4ca6c8bcf0ba60c32951c2b906724bf23f7c6f10e2e0bcc61b87ef0e714a7633884430d31383e0e8850f1c36143c0e886f1065a48341978c351c1e2db4179955ea4db202418847e183ce1f84a7c51e38e2e176cae292cd23c5472670c8af71c2a35ec5e680ad2b8a08a40f387e0a27b1c5c15c875f1c3238545e685db1bfd3c4e15c8f12989b3134621859126fe0baa711c55927a5380e114830a98671cbc89e4c1f9b36135c6c54c1986de0e124d9d1c7248a26ca608c5091c312c5e342933092c704d44b149b3a6861402423c62f0809210637782b905e607349e18b5b1011186e37994d88927056457942f786120592175c6ef27d1074617b884710820cec4d981d1162e14c4249929c83a30cec15c871705ee186c42d92ab0fe24e2417986f329b20b2416382eb05d21ce410184d703a21ef444994df0a7e49b20e8c1bd03a126ce17b88470ad621047769295117e26cc94e46bf861e472435f4b558aa2376a58bcc3306562daa249c8b7238e4c1458b84928c2b4a5445f880d0f1e11e42a187790c2a140258bc32b2699125622e8e028927057461942f790820bdc24a88471b62124c6e4866f27c6089c1958b548927210417b871705724e244238bc10676186c42d832b05462d541138eed27c64a5433a867b117e370c6b2929d16e2114c7a7852b1b761acc31386ef0ba64bb4ac387350926365a423c717108d125642082f70e2e125460f88478dda)) (q (ReplayFast.packedGroup 6 0x346e32894e499f70ce498849b3830640ba30ad36d06d10c4e2a184790c2a26cc18988b70c2e1de2655ce4b18ef145470b4bf9877a0e820b3c35102cd1b0e3618e00976f046417748338e3e20ca5dad1db1e252e8e38c8778971b1944acb4b3b8e422a42568c47725d109b6114826d1a3646ca361c50f1b5d14063618500958b165c2ca860693cf11e4aae48eb91d6279c35d938693cf48dc35b88ea92ff0cec9ff497b8c861e8a4b7c71d27bd25b619b8f1303ce346c13547c584561f12450c21b03b508d615e82350639226604680a29113073477c48338cee48aa3e6c6ff02120b2a3e2c69125251c2604580308c1b0d042a987788b6318344b694d10f450c3e0d68041007e0b720d6c1ad0f9a14349f881ad0f8a13543e687150dd6222439a8899106616c42a292711136491418787090d960c7c62d95490a0631dca47919e8b631c2455393f1035a1c242d894d8911336ec9f885dd0ba61f14248830f0d9653d4444868321ea4fd42b087808f9b1f349f8896f03591f363e6830f0e121b2c5c6921b1af51f360d68527061e1f343758dbb27e206b43e284d508ea164438486cb15ee153c64d930d27f233ba3e6cdbb27e206b43e284d508ea1c543848e1905d622644198af70a9e4c8c64d47c5a7e206b456293c927e206b4562886b0f8a36ec38487cd052e228463b829712f625fc55381ab193522865688a43061d1f3638487cd063e316a3e6d3f1035a2b4418787090f9a22844f3884e91434fc40d68ac510d60c3c38486cb27f2140c70c47cda7e21c5c0d68ac506ba21ac3e28dbb0c82478c450831f15a21f1412d830f0e12332c3e68cfa958b2b443e281ad061e4fc46dd87090d96388c2ac831f25d61e1419a8b8d109e2b1414b8cd50fba0cac59d4b8d8a4e06b2568c31f27e206b4568870927e206b418f87e0968f40a4860818922252b4656882970a1a322a568c50d19bd2b163208a430b22316c5538c770f82326a4f3ce2312df146c4354889835a4fc4384831f109d214e556829715391f863f08c8e909f32ac14b8cfe8f8b1f140d6830f27e21c243659047172a0a5c18f8ba28fc30a5c67147c58f8a06b418793f10d96411c5c78297063e2e723e2c50d03591f063af87c08367175c44e41ad836606b4220c5210a2a366a192c47902be14020d6c31f061e4fc437586cb208e486c22089751c4644d419a852b035a331c5628bb51ac2357c5fc8c72835b0c3c3658441226a14ac4ba83351c46411c18f81ad199e2b4c5dc8c7b1b1608a405682b9023205644b741ad861e110471186cb208e36ec0d986490eb20c7c9f885910dd60f540d68aab14f62b4454c82290cfe1c5423c82b9279d06b61ea830f0d96110489a852b12ea0cd471190471b7606cc3248759063e4fc42c886eb0f8a0c940568ccd18a611e408c815b035a14023e2cb9b176e2e340af871508f24d3a220c6cb061e411c0d993bf0d960c3c90d831f0882331c562833d1ac21b2c187921b158a0c7c6638dbb0366057c3e2832b168d1f16444853da5124032220c1b30882145456944418cfe0c3c18f93f11b761b2c2208335067a1e1494f8cd70ab233542ee8ccd199e1c4caa94441863e1104667851503651106056867f061e36ec0d986490eb24fc42c882290a7a4bac22087c18a920c9229ec2291b7606cc32487590b221bac295832529fa31ea192c15f07aa221c405884f064a4cf2220cd9f0fc231ea0d9c709190e1c2418f8cdb05721f045e0833727e21c5c1149499061e36ec37586cb15b2486c6b2867f015a1f846e192eb0a5615646d28d97270255720d5c53d067a057c1ea81ab0366202c42787c4864b1b1c28041b3836602b433f83d5067a08a43af8591243a20a4443832504da09bc983864103fe11044f347c1a7b60c3a0d5c15f07aa06ac3e09245238e1f1628086c7238506b642987c503590c3e187870926aa374428a8da6a3971c548e553eb87820e7a192c59106494d56384830f25db149c976532d863e059264ec2971939129e08c84a6a59318ec1fe4e15a2e2167c89d4d7d8a7a35f2631d2c924812fe638a8479057255725c5c29718c51f3636886cb0aba4eea385c347171517463889354861f1c2c18785d10a9614349f88709154e0744a6c45d18ba20c3c29593f11b761c2436886cb0f9a2bdc64d8bcd0aa2154c92a8ddb1af622ec9dd928f29f238523e6c5270e1517469f88709063e1dd418f825b0e160c3c29593f11b764fac556932d0a7e15442a9834710d6337c66485d10f9a493c2918bf929994fae6dd86490e160c3c29593f10e221bac0e88a9d0a7e15442a9834110d6322c63a94e50ba219d464a5355a9d20baa8c2c8bd24a934f633e95b68e174fc4187870b03a231ec2a58a988e170c3c18f8ccf0a962aaa382ccd103a231f22e8c6930e161c1436886cb2ad64fac1cd934909c6139c2e89435042e0064a21860b130202cc2194b6b8d0a10c23baccef03a2326a1aec4d910d50c963269184861f1c249aa835d0eea143c6dd93f10eea2dac9aa830f0e1238641928cee96d72fe49354325a6aa1c241928d3d1b7619349aa93f129de1dd443587110e121bac64d8af710f222ec45c86dd10b655ec2e985d72a2a3852192c70926aa0c945b555158d024fd2a66cb9d1976125467553558a4e1dd2996c31f18a90e661cc84308a0b1a0428285c903c6) (ReplayFast.packedGroup 6 0x3a8461d87c70dca1b3c199942d05ba050c13e8c3d14e205c47704c3d82b22cf4770818102de394a5bec889069a2474425859506562ff46218a950572192437a8c9e914318ac31a85950b2e07248fb8283069a2f3c450832b17fa310c54a94ff2b5a4a8a450c7c70dae18ac2ca86230b361b3c450874d0d5a4432425c91d111230ec2cb8e49189e1c8418f832b1a0a2df415c82270616202c947884b285a30f458981591d9252f472a835b05b23fda61ecc3b1112165c7248721123a313c18f8d0505720cac5be82270616202c9478c3d1097165471f85971c9218ac31a8623050a078c5f086ad1096393261ecc3b123a313c444832b0c6a18ac75087c70dca16542cd86cf1aae0b744508c3c98933a8c0ca8e74947f0a145f08bcf1ee924764448c49123a28fc1a68ab7956e056c6784c49911224ce5e78c48923b0b0c31a862b11123a843e385970b362474808827d050a07dc5f0807b213e2f3c76b427d9aae3b2413e89329aaf00fc2cd8599012203cc01849f5862a4d1248ec2c313ea247461ec889179e38ca4fac7c71d1e4bec4fa4a3f858618d44448c3b0f8e188c1848333187a38cc48e8be11aae28fc7239508947f1f1c8088a3f1266391e0ac955a9c671f1c36b86cf291e1d348864c498c5618d41418be11e8530f64448bcf8f8e1b5c31186cf0ba6210c3a68c3c9113222461d8be30a2a2f3a61dc6230d9e1db25f0c5970b362e9610b81f696ef3aa475a85bb1d5924ce7618e9f05c63b1a444c5970b36096c0fd8f15174a24cc2ca85970b36079c7198889062a0c7c190835b1892077c5bb81cd1dee3b74760826302de39e4a168e58974b24cc12d8ba503ce0d644444ba58b2e166c5ec49339266165c2cd825b03f62e9478a48898b2e1654719859b063e0c846248b7703be2222499c9330572165c2ca8e0310164a5494788b10fbe38cc5f0832f065a16542cb8e3316ee53bc6244be1a01a39225ecc1fb1e2924ce2cb859b04b607ec78a86d70d9e1f1c2e9874d04b6165c5f0829712652e9666a81e717491f1e3e38f751dea30ec1ab83610f8e3a6c5ec8e279e2a389c7a24bd98b2a165c5ec8bdd0baa2f5a5f0ce471962079c5f04c3b8c5618d41b08c3a9dbf16542cc86cf24420e2271ecedf1dc930f671e85950b2e25a461e8e429df73bec1dc83b71eb93bee7b08f689dbf3b7c2dd8eee9deb165c2cd941a9c5738ac6d985271c5d38ae290851b1ba1294e7a4859f1df524ce2ca85971b9e36f23a3c2d10e8d1f1e2cb95150e92165449992b507961f1c1b1858e926724cc5ba92ba942737140f38c88926754542fe87c70e92165c2cd822103ee18ac31186b11e9e4fac7158ef50b2e013c4c48a53126625440f38a131e1e3aa424d8f0a9deb545417e8e2b0bfa1f1c31586230d6211942cb859b044207dc90a91eb130a294449889f703ce55dc7464e2b8c56165c2cd822103ee18d461dc35705051f1e1ab862b0f8e18d42cb859b044207dc1b0828296eb16542cb83cb27291f1ea8a87490b2e166c11081f70b2a0d5c17e8305123a2dd4a8b83cb256a30ec3e38e2b1e891f1e2ca8bd712621f1c77f4e2b8b2a165c1e592b50d52389e1308f209877165c2cd822103ee3c525bac5950b2e38ac7138bd5194630ec0f38f051dea0cdc0e68cf506422dd2a8bd5150e920d8c3cc47c7971224cc0e694030f8e2c6aa8ac5970b2a180411093bf257554260b289f4a9eb1f6c12154ef9baa56b49e15441a88247e2a74c3cd29a13fde7fb817902de3a1aa6cc221277d534610f8ac4a57718ac31183610d613a6e31586232575230e4618e9a9dc3395c770823d1db9318e63187369ce33a7c73881891d79533610b81f4a97b3b04762823d1ca93fde7fb8e88a9330f345624e8f9df23c941628e8ea91f18ac31186aca9030fdc1c24f099dea167c7844dcf9b8a175c6e754499dfe3ccc1628e9aa88701e403b8604a7d7165c2cc93ea9c7b165c71e5435878a527271ece3d0bba17547234e3d8b2a165ca938e3c84971a5c79041db8b2a166c125821903b5507e31985950c4616641e193ff88060e229fac5d722194fc63a783cd23dd4f7e07c941ea7b70f24237534fa69e1b0a9e7d5251b954f2611295bca77f0f2c562535389ca4d4a9c3cdcb1b9e17746de53558ab21e129a7c86b1b654c8e991933da1d605dc7d5532382e205f47d152e9a5d2417c0be8f8aa5d305ec97452b187924ac2884d1091f5608f4887531190d61b0a974c17f1f554a4e8068d9ca4f304240e69068a29345d48a4823d1f95491631094bca45700fc01e804120d23ec40bc9108a3c721ac4f151ab8af615e48d551c3878e0dc28d9c5fd0bfe02028d3c44d0865468e81e84138826468a889d1ad234e10348204e4b8d0a014c02683d724f138d67e590fb02e6421a3b8c67b0ee1385e1a8855b24b538062f595749b8f0104a244dbb809e014c26849d793ae27540184daf856a0bcc24244b38db612ca6afc44d080d355e14e825899fb199c93b4cab814a02a432d808c98ef014ca404c4b8c7618a44e7426fa502542413747fd8ffa49324b6c67912d92de633e88ea92d325a45bc8c77065e392a4b4ce17195633f44b485151c9525a64b4832d189525a64b48d57044e385c0ae82b70622202c3ec91c5241a073471a49699c2e05741969221241a312c6e386eb12d238d2655c3231955))) (q (q (ReplayFast.packedGroup 6 0x28342ec85d709bd260e41a817b24dd20d60bd8e948ea31b5c36789d90e963652051c835272620d480782d101451abe044942d053e02da2b7c04f1305028e51f8f4d134618ac311856f01461aba2b7c08302e21b5c51f86cf0ea23d344d18ed71d9e15bc4b486971d8a028e0518025179d20d641a8f4c96631bf4adc4a3f8b2a1664a328f4c89bb0ed422392c109b920b609e8f2a8f8f034c73e47a99b56175c6d4456f9da23b5c3998ec6874f165c61f83a70f8e177462244818a2a34a2125c52725ed020e0418ef11e9a20b4a1a8e81106a18ac319804d01b228fca26856f011250b424080b7053a3c74624824b0f5225a2125c24b1ee928fe31186330b2a16649ff482d96fa3d323e4c585187914d62119102874f165c6238c3e870b102429d8d82820f16542cb8106839f0eb4a5c41078d5247ba041c0ab1e9a18ac31985950b2e0e9c0418ebd0f92268c77380c902ea3a24a1a8ee90aee0ed408383e1070a10d4772840d039e111c775882d16e651fc798815902b60a646648d711ae635d4808938f064e15640248d7b0c921bd47394385819202ac31586330b2e440c7378409086e111c260882d053214d2083c9a31dce02ac31586330b2a16641c28079077602a421a8ee5065e041a3e4cebd02ee395a041cf4d01061f2250bc6d70c560d6c3c147c9a83e5272083c40d020d15ce2c1921e810702ac7a6862b0c66165c06f89a30106440c73784370aae20d40dd4083874e020c7a68633134618ac0558435142e188c36785730b021db43e48d710a2a36022b9ca170ae520d603e949c8f9314842848d7a8ae718cc4d1862b015610d42b786230d9e1db478e85730f530d8c4a445739b0e14546bc456f8b2a1664a324107820e344c28a8d08820f144c2948d7a81073d344d18a171662020ca1a81070ade0f8451f456f8dc61b5c26386330c5602ac21a856f1ea23d4c62791bd0ae515be0e78f5d092e13f46b341cf833a0324a3f87a9106a15bca1e41078dc61b5c26386330c5602ac21a8ed11d9a3b3c24b856f0b0e35a2041cf4d1662268c50b80df008a16542cc8ca5078a0e141f08ca91d9a3b3c74380c90ade0eac2238831105a20d43e48b73010650c40d3835b1d91020e01b8083001e47e4051823b04a63b147608205039e041c0314ca9833a05d47498e91019215bc1d594b328fd329636b86e3098e329474a81751da13296319862b015610d46528ecd1d9e3a1c2459042994b18cc31580ab086a05d427e8e91092e359a598ced3166205d474b4b319da63d544d18f5f0756032436b86e30c6618ac0558435142e50d42638f670aee313c3d48835088e0f845984c4f819250bc9c78eb096633d7c7b385770b0e2cc250bc9a3142e3d8a624c9a31ec5285e2cb8409220610347ac49a38b2a16641e194808b4f285c4d185a6898b1314624849709323ab2624cf5309423aba384c04f01f21c221d3cf4d16fa0e9a621ce8902fe395a61ec0e717f3054c0dd43a79e9a165477884bd074e5274035941f0e1203e475c43a78c6618ac05584350dae1b8c2ca8599022e52741c49435074e49741f084cd0ad63b7c7ac8f630192103422388311b123db409a849b09ba149c6b64be181be06ea5ecc14b03752f3ea4e807d02212df61e1949c9663342c2898d70947f16647a68595071126262888ad2930f142c2918af6930703c491e4933aaca47e248ec025275d22861708058913701346ab48758b2e16645fc47098b36166401e87088427084c13a887491130224051484b842e4efa3e3c5d70baa25a214ccc490302060c736427d8ba61d32024c7c71e6609f402482df0b2e166c14c8bd88f331a6c916897a8533012419a87c7179e3dd431586350b2a165c5f082830546212c300427d8b2a329414c832f16621934444827d051a0cb4191891d17e231746ea82271d390a6613e898513121f1c37286cf1136076c157829917e20b743cc86d70d9e1d343a7814f23651e66444827d11360d944c2898911421aa4a6883cd0f32163c65148a188523bba14cc8a1172e09f4659889b05522cc4112828d0b2e32a42ca8ca50f8e1b5c36781cd13a21f5c42c94ff227a174c14c48a184fa0a8c44dc27d0f8e212c45048898b2e32a42ca8ca50f8e1b5c36785d30bae0a663a68cb084fb012419a85970b3609f40fd8e27172d09f63e38049066a1b5c31586350c461b3c1418be10e9a1ab445040498b2a09f465287c70dae1b3c024874d0ba60a64197832d06462cc45f894ef18b90a6613e888900921f1c36b86cf0e9e1d344c289890c56188c65982990d6217fc4528ca30a32322214cc59504fa012436b86cf0f8e1d3431986230b3232b414c8c8928ca148c1fe8c708533165c654866d0b2a329432485d3087a4fb480640498b2e09f46548595194a32c42eb910d1e8a0d6c13e8cb1111218ac3118695291e1ac45f093bf03fa086c44d8595194a1bbc2cb8ca90bae260c4c387c71e423ccc77f8f151de23db4068813d123a32cc324900d115e1b742d083b10092073414c491d8b2a2474652489b8b2e09f465487130b2a329437785d709a63bfc39a889b0f164034659891d865e0cb459881cd17e122862cb8ca90b2a32949fa8cb084fb09f4444c3591e89212e36b85950b2e1b3c9f8874c84fb18d43158889147e22244998889123a212c450834d06b62df431a862b1112) (ReplayFast.packedGroup 6 0x24dc0e8893494a70c8c51f803f0082294c93c898e94a70c8c5298019002e01044f08a5b82d205748764a53856e1bbc32681090a1e56e42e985dd061a286a51fc9ed0df60cb44a78323133e04244448a1c941b282429289ed12be0b940e88323131d28264f88a59104a0c7c3c4807100de0c1c4a9803f021241ca3f4c7e905c927ce4a385dd12991fa64be81d10fd127be037801907364b624f1c5db146d0dfe1bf937893b31bb41628c6291bb1644914483f88f220fc98448d991b2141c46e49a3833a06548554983a00a06647f0456fa1ce4d8485242e585ca47c42b7495b8ba653ba4a8c9952436263249fc9a5007e006400b815d02d2415a44dc9f72aee084c52289550dfe288c4448323134922260ae8a268b371c0c97a456f8b3627dc444890b04562554084803f007a0104021829d2106096433086670ade2912444c59b13ee0b9411d8955021201bc036803f007a006c020804300e201cc93c8f8b256e0274a09865f1381166e4fb832d0b3520d61bd809d1f711766202840707ae11ba2b7c37b13810b962ec856f0bb20b9400c801702c10b962ec82e5131e235441a89e300de01cc27d895f0672222492889de911301bc00c812312be27b426b811906a2431241ac95f00de0064932812713be235408c93e513c10b961728835133e25e43619265141223944448a590a1a2872444c213147a287443ac6fb16dd20d6172806f00e621ac93284f710720a5c41a483980de0064093803f007a255c4c888d109aa04648258f9702e6426241ac03f007a258426a84d9a1fa422c0b98fcc85cb01bc00e80730ad613ec41a82e5107212441ce8889052e256c26c92d712e5136626c8874911301cc00e8491073a13644c68351253e266c43ac38f234920e643a925113210b9641a8a4305ca258414b899085cb20d426c8875132614b44ab871500de0064521812700da01c40398351253e47cc4cd88d124e2046441c90c5216a0b94aab487589b20a5c4b29259119920d62818a1c904b25f414b89a08fa3265c10989a08ea325c4109897c8bb31d442ec47c78c9219444804751a49201c434883530462006c3a8828b253e07da3c4c97d12a60bcc52c4751803249f22ecc5d913ed1c262878a228bb30c8c2cdc52714bd15be4c289f714b60a5c4d244d18b2221443e989d0898f278429889e2887324ec2a389428727276c2a38a1e86ff25544a28531128509de02080430cbe09da14dce7f1ba909deaa785b30e06182210ec43f26b1084e3838af083db0eec60c41db806a011452e41bda6e606b4a1f414d8c461b3c3b6884480bf1b5c371805f0999040e31986230809017e1de895080bb017c0608083019603142ec805d1cc2393c08382131cce396c0818e5f06da16ec0a68e53037a3954077818103b60e5421c89f283b7040c72f808306ee18cc250849b1cca398c213857f0792508a0dec0830206397c1b6889b297e3944732818d094251c4449414d819601742ec8e61020e399c0628e4f0426396c0818e5f0b7606f402693df029906f604185950b2e010451b859f1cb1053602e80cb0bb2031472782131cb639840838e670206397c2dd808303b639642cf83591caa16542cb8e5d030a2c0202ec5d900ba22243e3405d818a3a0402e81038846040a02ec5d900ba020c026837f0dc652fc384803d0426041c2cd859526ea1b5c2cb84d1085205ec7428e971d163a34748859f0b7612846f441038b2e1664a37405d811201748da85d880bb040c01e80890bb2041c02e8eb51dae15bc0b68e9880bb166c2ec859526ea041c0448409084e108c0a680c1037a061c02e41bd8426020c36b862b0c6a1b942cb8ec31d823b341c981bd04ee16ec4128789063a3b2466a87d100920cfc9d6405d8b3617642ca9375020e02240818409084e108c0a686e50dae084c02e80c101060ddc31586350b2e087413b8789063a012405b825b05363c242cf8a5307263be42dd882519aa1f4419d81ec8537108c213804d007a022491e86d70dc6165457785430a622b8457d84c702421134958829b26c509de13b80b6843b020c2ca85971d4e2ddc2cf84fd1c0d05362ec82130182020c2ca85971e223bf47698f551ee205342cf85bb1601041e1e58106829b061405b82771e7d040e0818181031a4e2c2138ed282071764044804d007a48f4075821300b6017c0608083029a02ec20484270846040c7888f0b06da12843a8811c82071b8c3728117020603ac2ec805b018220d44f9811b098a0b8ca41821d1e5a1284794483580be1eec40c817101063b4ca258ecc83d70db41c8414d8b3617642ca93750112013401e923d0dc61b9408b81030426017412d8277029a1ef40b887d11d863b040f59486829b03ac2ec8213009a016c06089f30236124443a883505ce0b8c79b8f25285208740a692b11e7520d60758f051e160b84a148f031e1e0874a4141eb8b3616549ba803d00ba030417382e31df23c940de821d16ea05340f580811e860ef42dd8f3683d307a408d47518f7620641c845d981a23c82041cf4d286a020a26fd1d51881028e06d928a8107020c0be8e6901063d344d180a301a603443e388891e35028e7a680a3293a01e40358595097a28fc4d18083008610a426f817102f63a1a26fc835282a1b8c77d893f0dae16542cb8709292a13344f7832f13061d442938ded1be6)) (q (ReplayFast.packedGroup 6 0x1cd4413886491ab23f428388fe90cb016418f832b0b9e1f1c4768865118308a45bc45c186fe0cac482437f8a4e17041bf48798a4224822e0c1ad00b224644d584db13ca1bd418f85c1131d0dfe328852700b21da438e837f125225341a2867d0df253921bfc07100b2006c0f98767007e00f4020804306fe3dbc3cb81e50cb2245449c89b5136e0d140e681e71f5a44b4492906086ff01641bf900b114e22f492a891886ff19443b78059121a253c49c867d20da0dfa415c6550e711fa602c803d0086563491b89150cf638a448b47718082010c32a85b30e72174c3ef8a4a8e7301040218a7e8e6b196432d88f48c37016400d89d5140e42ec52445cf86560c7c479459b821224d22afc10912950b96084893884eb2c6449a422b8e06136a02cc0590a4e09d202cc22b06420b94484831f12a601645208275007e010493c405985ca016438184db137a08ac1908909063e254c236827485cb0c8c115c27505ca1d6c11587d11342164437d832f065a23cc49b81cd12ae1c7415a810905961fb442e8477132508ae115897d04560cbc478822b065a09d43a889350df604244448964890b1bec32695ba85931bfc326855e8457173c172833b045601642428eed252a22fc2cd8295042628ec164924f146d166e1728eed10161b7440482b906761c7413a80590eb6164437d922708ea11dc30d8a55141e1ca40f28659137a0dec6f7859b0ba606b4972466b8a4a26e230dc32d1436250c4ad830c890b173c11584851209173e172866f0456173c1968b191211173e172866f0456173c58c8909042624022e7c05905ca173c30d866b294a2422335cdfd05c9186e3378b1911e9173e172866f067609d41bd859b0c36217c2e78b1911dd186e13a86fb0b220ae4172871d0eb6476c42e8eed08ee23f22e7c05904ea0dec01f8043237e37bc2e985d50212240c83a872706ae47ea2cdc90912a63bb4ad691be845709d402c803f007a006400b8041008608ac197829d08c22904195825912a6042433389bd06f6239c0b0815920a5136e02080430cbe16da263c10912991236337869a890b0164752890908fb195c8f0446d807e00f4084809d1f15118602080430b350e4e0f18f6e852b010c520879714a909d613a805905ca01bc0368041008601c4039895f13ca084c3cb87030b9e27c44f585b50b6e47cc321866f0ba61884314866111f20a5449e900b0df222bc5b18863066a4a1a14ac2e5063e2c644c7427584ea257c14a8059294a26ac172805923c2195c4f5866f0cca23e401f803d008202747d88f8b039a05d42368a5c85db1c9c2f5874a859317ac1864295a01a27c213ac2e5114e22f413a895f098e0a5213ac2c90a56229c45e82e512be1c7413a9237068e235213ac05905ca19ac337867b0cea27ac4e189e91ede17ac22986ab0d66189c13a84368593229c45e82e512be0a5643c88d480b30b941c987710dda282402c87e912be07444c7831f127a402c0e682f3056a2d6a02cc2e507261dc437687110eb601bc0218071105622b442d8059060e0a544f28971128e0bcc1648738852b016441588a723b628241728771052a074449a93c30682233214ac0591056229c45e88ad10b64aac23082e507261dc4376804100860a542da85b30d961b4431086550cbe0bb423e89390a16250a23ec82b115a216c17283930ee21bb438884850e720bcc23e4485872601c40378059060e20ac45682e50ee21bb4388875b00860b2423ec52312b10b263f882f3056a1214164848d1e4d0bb6388895f13d224f44f585cb05e60ad493581e30e7214ac17684d3022e126426589de852b016441588ad10b60b941c987710dda1c442e98735052a13544af861b12790a5641588ad10b60e4c3b886ed05ca1c442e9873509a61cdc45388bd115e218c2308a090ca201bc00d829505e6255c4b9896104620d342f1872f12ee19bc93593c10a5651a423e429590561dc41728059114e22f423089351296178c4a682d7068e232a02cc82b115a216c45788630726282432882e50ee21bb43888041008601c403982c3035a0c7c50688270b6a195432f85d30c121cdc39a82f109a60c3c36d86e700b2263c4ce898b09aa19bc34c8991087e27bc4c64059828200cc0e8895f118225dc26d866f0d360a5402c4a0d93ca25c414b899688c30e4c50486510ee21bb4973846110570e4c3b886ed1412125e32887a288c30b943b8924f066a01b4038806f00e616e48f987110eb622b423085db092e28ec4f289710d0e0a8c14b82830462265a24bc5930082010c2e985db0b6616d432a81ad12ee27ac6d7894c88c322b442d88af251e0b941c98771249e4a14295806f0dda1c4400c87370e6a118441584d3071a125c16f940112c128263b882e50fd223e4190898f03a2257a3f4c52707251dc650e83930a1a27b21c9ca0907260cbc47c86f18a1e23f21c9ca3f14b21fa44a98a0d137a27c4172803d00862b844d0876504621bc445c877115e238a41c94af180e201cc4be82e514aa4ee452082770cbe484c1c946f1947e29643f489530de20ad44be46f1947e27c452c87e912a61fc4378878926bd2b8618488248ee300f4021926b0ee2295471489da948f1c745234a5d927a0c9c4c74a3f842628fc529c9e50a1e285251fca5306460cb451f82e5039a2972529c323065a28fc1728a5314bb) (q (ReplayFast.packedGroup 6 0x18143a5935309a60f3c295850b137226bc45a89b6879f1c948fd8357264d09ae109816913ca52944da850b142905a60b4821314a505a602c8169123e143c48c416982d2287428789ec84cf00f4021883482d305a4133832d13d60cbc49e85dd279223e2133c16920da26ac191832f131e23e44af8229066e09aa0b4c16900661c220b4c32d042605a41bd82670a160f9a133c37b0c960f8402c806d007e00f400b801b008601c4039860b079e290c2ac80bb08d64bac0fa859b1bde42047a58fc5206a465c8b2885f098e157c1f182672941166e2ee85d714910f3e03880730c160dec037803f008613dc21c85dd098e0f3c503443986f6274a0b4c4390b3605a428789428b3701c403982130c160164036803f002e1cb4521855901761e042cd89b90472269c2ee8fdb015a234a2cdc62f0c42273a0b4c1690a1e27e20b4c07300de13dc03882130872182c02c803d0036007402184d50b7a198c9109059080a1b2c1ce862f25aa01cc03784f70dde006400b832302d20cbc41c8297056e1bc44b9859b169116f601f89b9047217748444439a0da143c4d843e793c201bc01f804300e6388c4a184f713f204241e7c4d520fd0dfe32b86830d590de602c801b003a01cc9e682e58d121cac14ad2eb0ab20e7496a4291807e00f47dd817f20dd09ae13a832d04d509d60e68793278509ae292893c84730b944d5403380660cbc01985bd0cfa08e419185c0847316f411c8275052a0c9c0198291039a09aa193c94d051e23ba14ac23900da016403882b1007e00f4838829382fe3ef2148c06d00b201c41588213007e00f40208a3b1202251c147913b20e23ef4162916d06c605e48874275865a00ce2de837f00660c7c4d082290e6900ce1bf895306fe01b411c805900e200cc15885bd12fa1c741e7827480670a44019804122750a46019837f047229542de867d051e242419089a1067e08a415b83cf0ee61adc3f68327059500ce1bf823914aa23142de867d007e00cc021829505220a3c149890906420cac4d08953067e08a430f93e3056e0f3c3b98a590d6e1fb42308a4113e204249af908320f60de41ad880120bd0e4e0b990ee852b16f433e837f052a254c18f897d134208a49f1429586fe16f41f38909052a08a413a429586fe08e452a839307ce24242308a410c8200fc0218439052a2204246859f21060b141b0917e88730dfc11c8a5507260f9c4848461148219042de867d0082010c70a83210d362684440833f0ee50f9e1c9837f047229542de867d0eb60164036803d008601c411d82250c8e07341588a4122e23ef478f870309a2136c44189bd07ce46ea1c9c37f0b7a00fc52c839320e21c6448482250e6a254c162916d087227c239ac7350b791c661bf871914b10e4e1bf823914aa16f439c8a4107264eda39cc06d0472016403882b106fe29542de8041008619840eb85b70b66254c37585d329d625f238cc3210c3e2682268c0410086553c2da863f2a050a561bf82950b790c9e08489f0852b46144be42758642268211cc37f007e00f4193823904ea1ce44a98295047a27c40848f8a87270d144be4295807e00f4020906902fe3ec213ac239064e16f41bf803f007a0cb4135823d1f160c8c13a81cd058a1f447df833f06ae3f0a13ac5bd0cfa09d449b426b864600f40208fb1007e41a400c801702e605a487642398b7a0c9c112869506fe1fe411c826b052a29044158393149910e601f810906c241c21e7c2b727110e4e1bf8a590e22254c33e897d0f120d1415a950a84d70dfc11c87f912a60c9c02081cd22760d9491542398b7a19f419382250ff2084c1bf83230472251c3e8833f27860adc4059389243a1c4438c826b147a0e4c51b42398eb616f433e8327044a1fe4191803d0082010c326823910ca0f3c0e684d11f620f9c8a243cf8b7a089433e893710a2552a11cc0590036005c193823b0eb616f433e82250ff2195c19182390ec200f40218e29079e24dc4a1843923b10f3e326803d0082010c0e684d122763bfc1e79409080121962de82250cfa24e44c589d110a30cfc3b987d28ff30cb439cc5bd064e089439ac67d06fe0c7c4be93e313410c9e1bf83271212196c39a81e514b11cd61bf803d0082187c44889a08c3f1c442de837f27120adc1958952864f0cbc19386570b7a19f4477832311e60cfc11482b7112a4e2440587110e3248744838f5b12050c9e2de867d06620c9c2e0c8f304524f8c47845bd86fe0164496832d00b224341bf892d0426248c2e081cd0b79170602c837f125a016448f8019002e01041918a5b122516f619788ec87d30104021956686ff01643fc85c106fe190c2de83e912ad16f62de861f06fe19bc1a294908c3f1bac37b86f509b627922e0c31f00b2149c48c893d0df20dfc4bd88a7117a49543b443e9867e23021f2c5111435074e3278591039a074c8df83e507e253d430f41d38c9e217c43388510fb60fa4121406580ca006400b801d03a50dfe294852706fe170447e89ab0e6a41b446a47358e6a41b43f4833f0e722fba3f4c05910f11ce601e804111211cd639a80590082010c3f48649123227942d987390ba627a492788bb251e1f7c4af47e98fd241b44a2850712851fa637c886525ce1fa2432c7670e22219247fc6811c0123f629389ea90cb1cd40f289ec8b830dfc02080430b82) (ReplayFast.packedGroup 6 0xbcc08c82c7047a3e4a2dec507002e016403680b70abe05ac147834f0642231c398826b00b201bc00d807103e60c1c47882f3068616f2335c6432b41157e13586f302d201642af892d1342239c15b833d1486283c50f87150a8a279a2afc5070c8609ac379873100b201bc03883070cd60ad42af891311920ce464f455f8c8619ac179805900361bcc398806f00e6551c2ae899b0e5642ec90d899109f2157c4ca466b80b2243c4ab95a11199186e321855d866e538a283c55d03a6141c4b48059125205ac204826b00de01b400b801b00e202dc47181f312ee0c1c15a82f30e2e16f41a7899d112a2a44404912f0c3516f6812826322a915760e980591252238c1a189768a0f074c9e58a2d02d2141c52a416b83a601640b5855d0b7a24a41a78977133a0f3c524872b2436187e51685078a0e286a2dec16b04d615742de85c10c86176619a94e30e4a10241a7852112a117069e587e88b7b05ac321855d066a09ac37c80590b7a17041a788c9121e244c15a8c9e8b83190c19a86f929c619cc02c801b00e20d3c0f9895705e61c5caa393dd19aa174caaa45bd866a016449594e3069e267a2aec68f27e650ac0b588d90b7a15744fd45bd80de006409380590aba24842de896a8abb146428389e0894b063c0d090a082d71a3c0b4816b08da53ec3c4446d82d2239c02c892d04d60cd41a7897d0f12268415a8725237208a4521852b143e283c23c88970e460464aae84a5101105ae0b481d314aa05a44738059125a01bc00c846d0aba283c093816b12fa16f61a192cc82d705a450f88e70032005c1a7897d134205ac35c446d82d2016449686730d1e1e1c19a834f12fa268423692eb149911b6390950c84d709ac2368059121a00cc4aa806d002e006c038921b017624ec17288cb03ea252c056893503ce4072236c1d3129a0164486803312aa006c03880730e561c940fa894b129e18247c8893488731c9490d8073003a0b941cf806f00321564272940085cb016400d801d00e60b920e9c46d02d2079432d86590c42010c3cb843900660164037806d003601c403981f31ede0ccca07893114be242c95b89c103a62942236c169006611b428ec5a514bd11b628e846c8abf135c8c1451da7f21b6c1a78019002e058c18e8c4b098f05a413c446d88da10e40b484c7056a16f4379851d0abe27c22dec0591256267c51e8f131aba1dc22afc6f9056a0bcc38b851d00b2010402189e5131e246432a882b0b660cdc4f485d32631147638b81691cee01640208043052e283448989930caa20ac2d98cd508ee174c6ff44c78ed21d42236c16908da05a4199803d0082196c15484c704b113fe45391db0fc60c42263c1690066297c2948c4b138112ae01980591262174c2eb9555124d11b619986830b3a0164036803d00360074020804300e201cc32d95110552201c12c86070c761cac96a92eb08420e747119422887305a401e804112a610e4477865b055209642948c4b127110e6038806f006625542368307129e24d402c801b03e6243400c823b087212ac49b834f253e52a44a5812703ce131c4a386552a9d131e03880730b3a175c30390b712220b848b044ab852e24f2236c03312aa01c402c801b03e61a0c486816912a601b400b94d7281e07947b78659016e24e44a0851d1289074e3ac82250cf2074a21cc6eb0d9605a4019805912aa254c48688ef27f219441128935119653f449b4169865a05a21f3d1e3145d0f8e02c801b00e207ccaaa43cf845225b211cc99d12d225dc14b89ea843b166c4f142138dfa4ce20b4c21d02d20164036803f007a006400b801b00e20c8c19782390e021c941e7833506ae0d641ad80b702c21d3c3a681f30582174c10988cb121a25141f38936842701bc00c8123002e016403680b702d21d9c01f803d0082084c46887d1132a23cc0d881cd09fe3d940ca90de842701c402c801b03e6005c03680b702d2084c037803f007a01cc1f18923144a237c1f3c1b102b213fc871826321c10f8e15b875f09a608743b080590b221bf4a77841111e2231c2cb92eb23fe12ac2958473261a23ea1e7c21d064f1c943808783052b18843b642918bba4f22133c0590452089c4764239865e0874191821304ce1b2c3b5829104721a0c4ba833506b21ab42e98295147a267ca778906852b05a410991e3141a146c4af88f91082263a11cc16900da00f402180730bb208e2148c16904d7251428d893c84cf084c02c806d00e201cc3b693d90cc6182c1588239121a253c19389f3052108e6036807302d211c403882130c1608e433589ea847309ac11c85dd13da14944dd4239807e00f4020804304ce450c8338faf228e0fb411c426b842627944da846d1201099e0e688f9087223d210ec033065a0cbc44d890a82d305a423e826b02d25294109803300da00740388073043a27dc4d589eb0e4a486c14a89c308d627a41cf8605087e17549a991a1071e277a10ec26b02d25294019805900da01c410e89311382295c1e7890b05620a3c13343cf806608745118331065255dc49f421d82d2529402c872524360f3c10e89150a16247a1e7c9a70a16272210ec071042601cc0b48725052a181403694a5243611ac13580430cfe0f3c4d88a1b14320dec10e4295a436016400d801d00e61a2414a43cf88ee05a4392826b294a1c04109807100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2684114897d1e26202c3ec80191212552c0b480191212016449689a112fa3c4c405928f007e00cc52f801d051e29540328a41002e1cac3928a4d29f2296200bc1690032005c48440198656007200bc169134201bc00c812311ce005c02c806d016e00fc4de892d0066297c01e828f14aa25d41ad8161013a05647cd8f8d03123de202ac16903c900fe0b4801d035a136c01f8a550cb20c7c4d081e512fa296414b89f0807f05a402c892d003a00fc147832b121100fe0b48a410d2a01c4039803f0c1605a402c892d0ce600cc52f801d003601c418f89a103e625f411483372aaa3894526403f8d2a007402c806d00e200fc19582b0807f05a400e897d0066297c3928a410d2a016400c8017003601c4039803f0c0a1a2496a831f264a268402a87810962239c0b08a0f02320564849403f82d225f40388059003607cc496803314be555452685d503ce454200ec25d02d609ac0b48059007e010411c801d253e074c12f822b024e24b448a89270c8609dc4958713211e27648a5425f8082010c2da94f10b65049e0e9801b00e201640b5801d253e07d4172812683a705ac00e929f03a6006c021807100e61814304825f29f61884a0942e5a32609a48b4422b82d6007494f823904ba074c10e822b04ee292c2ea8a3c84ef0074209816a845726dc2ea89b4824f007400b806d00b2049c05d9031003601c402c816b003a4a7c0fa801700da049c05d826b007e010480d90151fb60984162902106c2409a00ec16b02d20d3c00e822b14b220944f8422b845601c4037816b003a0c1c13b834f002e01b402c8127017609ac172898d133e222c46842e58472190c11582770aba09aa115c07100de05ac00e830704d609dc15a801902460d3c19a8239002e01b402c8127017605a4496892b170e2324489864305e64b848148195218100761358277056a05ac037801902460d3c19a8239002e01b402c81270176074c0b48073003a11bc115892d122e248446489130df2190c22190d525c2065481e422b82d60d3c11c825d04d605a411589bd11a619ac4c5422b80da01cc09381d3003a11bc1f4401d84ee05ac037801902460d3c19a8239024e0b9421c83d1024e01cc00e839f04ba074c02c8071122e245449388c9123608ac1c781191246181486843d1824e01cc00e839f04d60ad412e83d119aa27a44db8a030ebe225423a822b0e46202446e8a3687a3005c0368059024e02ec0b483d113b6239c50780ad071e04647f443d183ce1c84339826b056a049c3ac86f90c3626344c7899108ea50ea13bc16b069e08e4135816900b225f448788cd0cd6255a11cc1d304720f444bb423983a609dc11c8a3b02d6174c1f1859b12d209744dc8413807a010ca7d83e58c42211a1e8c05903a624a40b582770ba60f8c52481e70e4205a452a8239147619243ac801b002e0064093801d13ae09ac19a834f133a08a43c6889484ef074c11c801b002e0064093801d13ae0164494816b04d601bc038807304ee0b940fa839f0c0a29241e8896907ca281c2ac8a1b12ee0c1c471854903ce0bcc8ac43e5807e00f41c78fc902fe42121e8c1d302d6049c13b82e5149201c411c80730c0a00741cf801b002e00644eb8059125201b405d8439140e238c1c780ad207109de0e9812700da01cc23783d0847309740e989b902d601c4039822b04ee4a7c1a7823887a3010c01e825d03a6101c4dc425f8082010c038807308c2198430485b284bb05a4093825d0a52276a12ec06d00e6074c09383e108d6016401e804100e20974494843f04be0ac48a488ec84bf01640e9825d125210fc3388169125a193c1e8806d00e6049c1f0846b02d609ac00d804100e2097c2958417082622bc4148863082a1a641c685d307ca30940fa89270b7644c220bc0432331104e32793b487cb016402080430ba6167c3e7425f80b2074c12e8929087e01b4039812707c211ac0b5801d25d60e7c12f84132359097e02c801700da049c05d903c84bb09740e9816907ca295212ec06d00e6074c09383e108d6005c02c80bb02d2010421f825d04be404c05688e684bf00fc843826b058a460401e83631f9605e4890425d8c8a09ac3ac86f90f4610fc322867f07a201b403981d3024e0f84235816b002e016405d801b00e222bc453882910c61a7434c85d304be105c73d838d2b4e309412e81f52031097e21f864500b2006c038825f04c6569c0f98f0c87d300f40218406858f18ec200416b806605a428e412780660164093893102d62694114816914be09ac15b81d314ae190c27f93b482d700cc0e9812714ae09ac23682c7146a05ac0b4803314be190c02c89310ce6402ca7388af148a218c34e869b088a174c1f489c088db00cc02c8931051e05aa163c033024e00f402182c71abe2702163c1d3024e00cc02c806d007a01c419082b12b36242a0b5c3211215049e02c816b024e24ac0b480590b8224b20b5c1270a0e05ac347826b02d201bc0368019002e0a3c163855f1342239c52c93cb29f628c4236816102b206ec1ab81b121c9157e321855f0d1e1764a7d455f8c861a3c163899f2b422392163d40f0642241a093c50702d6157c093816900b224b414783211211049e2af826b02d6016403780190b7a23241a78321285623b4093891b201622b43f8826b0de61cc402c806f007a01c4183890f056a) (ReplayFast.packedGroup 6 0x4a5a2aed2090342063c857411b8266046a2a6c1350936103426e430f81e60c3a29ec75d15a114be1a193328457054c115451d8dfa222213ac22704e9073e02581ce86271c6c189426d867a09b2259c6e70965146643587048a0f1d7444344ff8c9a2cc221fc685087d0a6e113829a870b1dbc1c244db828a06ea268c67b0c19132e33b93e8898f151498444ad866e2cea1f4c6ff07d107ae1d481ea89571cb49aa44a986a21f1224fc0c3266111ee0d6870c88db1d7ca804469867a5572230c659181510fe1eb847a887319b471244178e424a4220ad49d2421104e39793ba86bb0d7460f44118dfa31321f4c2b726bd0f9e37f935e87c71bf451343d18dde4ef2001c13500050e4601d943686f3005c1e6821f1ad50c46079927c861f052c84f831f02c10c360d685a88617068c09780ed094208749d54307860e447489381a720110c1e1839191031e4102183c193032240ca177c78b238e0adc9da861106150b9623c84a9266a20a441e42dd8c42189c21a42b3831e0684853427d8d961b442664277831e062c7f64271889a49fc21982fb274509ae87a82bb089e19641eb86850b32165c041946306ee10d4714940d0d5d095600b90f50576087c227868507ae21dc21894a701b60f0490186cf0dc61b5c56284eb111e132a123c24704aa099e217842b0c79097e0d682dc84bb12d49814241a30e10bc4b340198cb223fc7b78597038e3cd49fd801904e20dd4a04423f802e47aa05ec41f017a02e4237846901261a1ca55423b88120e146c1852f15f108e600b93428457497427c41bd829e06f210ec7a7103202c4008839083cb04e416282f883af03e443441d380f201dc304416b802e06dc95441698dda1bdc6d1412795a6149c57b41238a9a154c56e40738c8e0894147823e80db36f40e686fd0c9a0adc113806d1baa56e442f807190ce476c3ed831102e6090a036c06d1b7a19346e893b500df089c15b81cd0dfa193445788ad114e1f643f891db04860b2c0b9831080db174c11382b71b7a073437e82c3047601243b0806d270e373c32b86810d5a0a3415689d103c21f5c3e987f123b62264165831102e63ec2036c7610ba6089c15b875f1b7a07343268701191201b4037870f0e521c9c6cc8dc50baa372c1868bc31e260cdc509867910162024177928f11ba127c926406f856e1d7c37e8591009228cc3a586e923b611cc789885d17861c843918dc51b321a3425685c880db322415b8dbd039a193436d806d14662ed45e1406d861236f40e6864d19ba089c0368dd100de4a5445893b480df337411382b3062237440e686fd0c9a402c45788ad0fb21fc478b406d8ba636f436d82b30da60c349c38a331b4e476c0ae831080cb0ad4179821280b32bfc54f833b155d015609a811c80871c042e985d50e9601063938cd4807f08c4141403d802e02048f3821f0e9900ce32a85f5298500761708c408037123c244906480331964340845b0bda1aaa00bc0330032019400b803f1349005e00e806505660c3c1b0835700e2016400d81f300aa010c2ce8019007a0104039929f0c0e005c15c8913133e173c66a85d703ce3edc899823d22a1005e3b4801680cb01b403282f10086005c019900d115a229c42d91db00de048c959812702d20de44c2416980da010c00b900d114e476c09188ad10b60194178807100b2006c0f986f51e261c5c2558736824f01644938f1312e5048e02a805912563c4c4bc406f80aa005c02c83e70a32257c789891880db010c00b900d0032255c02a899f0e2e01644898033134a01941788071003607cc00b80430dea19242c88759115e22b436e928f10b6489ca7c8cd52aaa174c2d0873b0906263a032c0650032005c293898e80cb007419580170086099c032801d061e1b6c0388059003607cc02a801700861bd42ce803300e60cd40368931121e24ac4ba89290c1655548069569124d01b619b833d1199019629e830a80ab005c01985a5003a0bf43ab86db00aa1a54021859d035a0164037801b00e201cc992874d0c0a536c1bc92eb096213ca02ac07100b2006c00e81f3002e06b401982fd0eae1b6c3a680551ede295c1bc861e80ab010c2ce807100e618140b481e50cb2131a021c019008600744cb81ad09b6238400b4043803a0cac093801d0082010c0918065104e24044b88f1310164a5443188b100da28f402a8a3b0ce60a3c0b5406da482005a032c127002e00740d680651202136c47888f500da241c7899289236d01b600e88f10572010402181ad0b6a174c00c80170eb201642f2841080cb048c0938229003a01b43ab82b300ca19cc147816b1106471c3ea831102ee09020b5c01d0eae1b6c17e81ad04fa1a6a032c017024e074c19b8f132b9e4a5445887a300ca2792036c017024e016400d807103e605ac441806d03a60cdc789929511621e8c37680651479074e4b8865512ed01b600e81ad006601bc036807100e61a54339828f0d3613442e992b7147a555410e416b802e471c3c58f130f461bb44bc4127803a0164021892303ae23b41338059121e049c45391db251a2322093c01700b24dec48c4123802e007402080430c7e209c3e340658082010c00e81ad0b6a174c4138655002e1aec3768e0312d2202c2f2928f12ee1f7c524403f8572261200cc31f0039005e00e831f02d200fc4de8059125a)) (q (ReplayFast.packedGroup 6 0xb2491943e9865a22321f3d4a50a1e3cf21bdc051042e0202136c28f04d903d6a5283e70fa604249068729065e1d4419687010ec2473c3ea837b010603d21f3c32f241a1d443e9872906461c0491088a309ca473c2e9874f05e20d5c3a384ab07d22c9459982b51bde3acc1f343e98212164437f875f056e0fa43f987ed0dba37bc5a28b2708721c7483b9075090621723eac4c700e51f4e196832f0e02488458e850b164103d607a90828f9f1c9c8fd47c782120f8a3e2c32300d90e162b5838488ef2d9c70494ef19d5115623c84771695114622a8451010114c6298959115d914c62a58ade80b301641a085308f872ca419d8b348427084c75991be8c2334045fe8cf9167a1844021c04308211e8e87790fb0d2e4402036cc2116ae01b466e478d8646541c66e477986463402298c779194514b6296853f0a7214cc6ee452d8a622be42968aea8a6314dc2988adc8f13069484e4779867233d23bbc77719ea328c19b8bd48eef1ddc5cf834518ad1dde19f833b172119c655f834718d114ee039833b18ce1424632452f844e01c60e68a331baa01c427f40418c8e0734519873b0081131e19784c7065e10e6593833b066e1e32039c073116e10e419791c72786537c532443988720ad41918c5088730cbc21c84c786462cca21cc0730872131c45d86dd0646335439d920d197d131e23e86708873483421c8323197d10e63938073117a1c043c941a98e3a0ba2039c2c308fa0cbc3c480730a760c8c3bb84390e4e1a2c3bc81a9198a330465f919f1486164437e852b155232ec65c875d08f21dc46288723107e21f426986dd008637520d4c32f05861a2c3bc872708fa1c0415b93c323b61e4c6a68d5123e2467c2958a43278620343e188091076476c15b87010c8e4a9c3e28d37175e2afc6958119098e19cc3d1815f0afa06a221cc53b0f1210e415b852e88730c8c23e8cc5198233548f88b99051e08949068c51087232fa297c53b0f1211f438093c323b614bc6aa8d530e4a191c953920d1a9514be3c493c310124aac29d807308fa1f1c6ac91f114862ec45608d2d0a5e31b23e3c7892786202495591db0a7601cc32387cf0f8e1f123e7c7cf0fa31754a7747cfa41a35423e3c70123e21c9452192a7241a34ac55f852f175d1f163808c710e4a4a9c9068c688eef14ec19180730f1211f41978d45197a352432382b7278647c48ed8bad0f8a0a3c6a183cf18cd14ee039878908fa0cbc29d82b72786476c3bb8d450c8e1f149278d428f8b0b0c38087270d164a9c3bc8d408eef4f0c8ed82b7058611f419787010eee34e4298870523821c9c34587791a9a1e4e32692a68ef31c9c3e247778cde2c643bb453b8a7611f43bc871d0eef31b463285310eed1de623e92390ce30c8c660453b88fa35143378c670e3a1de469a854b157901ce3c480731a1614ec633871d231a34d229dc47d1a8a191c38083231a9232f439282b72786476c953920d1a8101ce23e87890e021e4c15b82272786202c8ed87d90a76344432386711a2a47c43928ba7254e0a3c0398d0d039248d42f28d0f12da317a338c47d1a2219bc58c8c5e8a771e2423e87930a7611f433885091a7119c633885091a7d19c6221867123e21e8c2848baa8f8b17948e647a38c8e4f0c4058863245d1e4e3c987a3064633148f88b9908fa33042218aa918561f9494d930719751e8e23e853b8cf614ec3bb87790e3a31b23c9c32319691e26197878916851e365a291f116291e261978509168100be016802f05810e161c285310a7e2b223c0c07f00f613ca2d3c5a71add1dc662882b517e51dae5fa82b518a5184662e82b517f90b26308833f06822a0c53182c914e518463b5861116360cf4538476b952a0cf45c446118ed60cf4308476b85922c1a322c5d309fd18461648bd68a7b057429e926c84d70cb458f425584aa09ac6064367837206dc1b3866109da16143224367837206dc308866108c60d9a3b4c46508c608fc3a986a906d11d463a88b648eaf079c33c834304520ae47da88968ea3143c5a8473b8baa3752332ccad18e21114651445783e6085410b874c87071994536866f16322a82145d52301220a2a16ec07d25fd086e10d822104bd0a9622b82a501660b743584373878e0dcc1c341e987ee0e0a057c08d2909004e28d9310801f165438186e8801b07fc00987a5015e003400781e88e73053ca2d473784620d3414347358e4e179438cc7030e990ef61de8423295d1c2632b87088e1b0c8c1968bfa8e131c9c2f58f3506c247ea382c67517451bc682c84bd04e11b9e0a0879a8d7321dc6c88fb28d6b195c35846af851e54d234ec0a7015200949a5469b869e455a32ac7250e9d16961a285a482d719542ab8453138e3d3c2fb816b27aa173a305c55123d1116618283030c1611642c74699a0fa090a344c19702660b8408d9453241519ae0798160802f005c9584661802e46ca327c01718ed16be00b85ae8c8b005c35a461f802e2c5a0dac0170369116600b84588c37005c4c04099802e0262308c017280510a600b84288c1b005c9c2460b802e4ae2302c01711ed176600b88a48b9f005c95445c1802e494a2dec017241d16ee00b92028063005c0184081802e02022d9c76502c916a65108a1113ba132c52745a583ce20cc91f8ebe8b371b8c36c86df0da250722afc0170792) (ReplayFast.packedGroup 6 0x2fd466692a70dfa1c6c42e41c58e8e4834380876d0cc60d5c31094fb00860c0c196832f03c20c8c1f481c517e649e459941c5a41a1c043b6866306ae1884a7d804307d2143c3a38303065a0cbc0f0843900e649e43f7407386763192021c32f0e8e1c043b6866300360d5c1b1809d2466029c014847e805f1d440178baf051e3532017c52519a62ef460b82951b6d006e1ab87010eda1884196832f0cc6188c3a38363060a0274191876100361d043a486e9038a029c01784f3077e1724021402f865e1c043b6866306460cb43b0862300361d0437481c5014e00bc3a3874906ae0d8c1b08305013a13b40398043808648ca0e2c02707cd01ce31085cb0b9207142de839d08ae02cc02b40438ec21c043b6862300361d0437483570c4253ec3318629241a0d8418182f1065a0c8c23e832f00860a0c03984830fae10445d940738a4a0d5c380876d0c4253ec331920d0e8e0d8c1b0830305e20cb4191847d065e0e22021c1c503ed006e1ab87010eda1884a7d86630c4648343a3836306c20c14181809d065a0c8c23e832f0ec201cc31c873f0dd200bc109801b008648cca8987d2803711f404e8303060a0d5c1b083630e021db490680730ec2188c39f86e906460cb401782130c4253ec314823900361fe414181c51749006e23e8323065a0274181830506ae0d841b187010eda1884a7d80730e7e1d84311920d0dd200bc10982390e8e17c4ab5823f03e2147c00d41f18c461ba4314862100ae0a0c0f880b30582159c9cc85a70ce108e63b087010eda188c37486290c421ddc14181c505824e643e942138e7e18842c783cb256a55ac11c845101ba0e7402b92d280e70d5c380876d0c4253ec331920d05e20cb4191847d065e1d2c393821300e60e2c241843908221fa46038d551ab209b46a8448397e633546608771197e09b4599441185e20cec21c8c6b18da2f9463485d5056e10421f4c32d06460cbc3e28cb7067631821c5c0730e021d2c39383570eda1884a7d8663241a1d1c1b1836106060bc4196832308fa0cbc29283898f8a0e245fa833b17cd0e263e1838907d208bc9b192e8871333543b58cd319ae09b62ea841080e71c041ab876d0cc61d1c1b18361065a0c8c23e832f00e614949199363298e015c2c7848319a101ce380876d0cc61d1c1b18357065e01cc2c794c7246501ce19680731805084e1c482130087146c2b583570e021db431094fb06060cb4197920d03c2198c178832308fa1f141c584c704da2cd43b58cd30086335a136c6110a5e09b2263cc1b17ea14bc60b438b865a01cc5ff421386ae1c043b6862129f6198c906832d064611f4197851f098e146c3e28cb718c237f4690401b86ae1c043b6862129f60c0c196832f241a078433187470646131c3f187e50426073400d838a8ff30d5c380876d0c4253ec331920d065a0c8c197851b0a3e0e2e3e283e9196d084e1ab87010eda1884a7d8663241a0bc41968323098e1f8c3f28213056e1dc21c4c323241a1c043b6866307125534310835706c60e2c1e1858f065e01e405494fb0e8e027429685630cb91fce0ae8ab08fd30adc15c8bf08fa714b43e946398e7e18e23f2cc0717e60cfc5bf47e3997e354419f8bae8faf0cdc19f8c708fab05cc0b7905a8fa7158c29890fe89c30ed4270478da0be415c0b78f8a8ee7158c2b0868f29f519c684690ff02da449a298c53118722aba298c15902b63392296c52d0a622bfc6f385451c09197632e8f8902ea3e7a32ec17702fe415231cc377278e020c797452f8cde18e4297426d84da1d42308cb531836320c6db8275867609d229dd20d00d914be9e28881117a1dcc4bf82271651120e5a78c151b5a2eec14ac2b7133109ae15b852e81eb4834673409d81ea0c8c38084830a76027466e829529f5027613580f5064614ec308826b01ea0c8c197853b166a02745558c53068e19740ad8cce8a7711f407a867115ae120c3c68adb0a7637f454c478d89562b4c2848ad48ce309ac28f815904d614ec04e848301ea0cb423e86710fa612ac3c6865c8fa730546d68db3056e47c45dd833d133119c60ac853b04d6027407a832d0682197460a8275299d1976241826b07c21ca4191832f0e021d84272874f060a0d8c0b28f9d21ce3b249b192fd1fea062484a453b890609ac07a847d065e2d4c533851f169e12ac5948b570e3a19bc4078b4c89071ca438083570e9e139413580f506460cbc29d84830c23147c668453b8a3e2d3a241c7290e020d5c3a784e504d603d419684830a3e3052241c26b0a3e09ac19a82750e521c041ab874f09ca03d4a67426b84d6529407a872906460cbc3808483114613942e9874f196e2cfc17882b70822483468e448384d6529407a8073064632dc55c853b067a349c8f88ba888d70f5c345843487d30cfc9d943e7804a0b02136cdfd18fd09ae07a832d06462fd413680f5065a11f4197826b18363084164cdfd17cd09b607a91f114860cb423e832f04d6304c60d8b81181209b454540f58a36529419182c92b6a5294196888d09ca1ca4380874f06c60d5c255874705e2228c2e994a501ea0cb4191847d065e04248f0865d0c22163ca6392330a4a19c43b884fe85935294394832d08fa0cbc38083e7114613943a7835706c20d8c3a383e9056e12ac2e9858f0eda48342c494c70796155c23580dd00ae))) (q (q (ReplayFast.packedGroup 6 0x182e0be817b1f0902e630580b88cff188c31983fc8c8b28e44974045808e0112308c07f0c2118e603c807509ed18761e686090c2301ec27b4401a7b61002128c24504a218f2052d48d01490e8e1df83a285d7190437793e105d5182e01380930b89176671d95451c6117560c5818920590116025804487bb10cc1df83dc8713401c1c490ac8b97172c58185db16010e260d0911a84c70e2413145cb8bba51422b7c62925910ace7f582b321850f76347843708660f741d0422f8d2208ba131c56f04c63fcc0d090908b9306040c5818d21e516f6102820b220d167e103820f227100e601c859f07661d122d4d02321de065485e459ba21e408c0c490bc8acf443c0c090bc8abb1574819911d0312432a120d0470f0a1e0c31082408713098c1c4818f03163f7a241c483200514f68759009032a42ba241c2b32229035e02680d7010111ce24184731fa514ee2d488e888db1c8c236452f8c861bb43cc451d82ea43ba27fc133209902561198095050913ce02983bb0101131e0778199202d01160228fe88967031c0668f7a890706240c7904888ff062c7f744778312063c864447383163f62231c0ef0d11115e32c925e88ab00ec968443982a6516a20ec5331af910463b1856284071044101820d03fe456a101c411229a080c8b544118402083c105915087d345740ff916c85f312ec2cd401d825e0b8400e945305f10f9e15f84b287270e4c54b834514f10e4e1a4870a83530bcc0f381a887170f4c4df4389a12a439c0c48ff484c7098c0cd8185032e3f82131c56f030606047f3400d84c60032020c383008206040c38fec87070e0c020898287073fcc84881a321d10c2e1d5840b06150c9e19383ef07d63f1a193d19907e23f2a189d023081a45ca182d113081e102c81d4303840e082c89d42cf87263ef2164c8ff19a901ce0f3854f071e01ca160c17520bd0a562ad9446847f1da423184650bb208fc156836884df089c475426da3b622f415c833b12dd08e60d682ce838b03cc9b24073815a19fc940826f0ff6187420e4017809a005a038d2dd05e625a2020c183134500be03d8b2280374834039804104720d6c1ac8335038a006c39291fb0ba61c043a791f1065a0c8c23e832f02ca48849b98725209e09b44468071005d01ce020823906b60d640e2801b0e4a47ec2e9832d0e021d3c9b991f1064611f4197876d241a198c0b2904f00e636842898d2080e709d40398b3f00e23472039c0730a262d32039c28f00e509d658f828f170108e61938040838b006c020872523f6174c8f8832d064611f419781c519ae2fd459a8b9b279208e20e2c323065a071429294a517e5071600d804123e20c8c23e832f241a09d40e2850f19d509d62878b36838b1c948fd85d3038a09ae2878b9c838b4f2404ec50f19cd0106a52809d00820c8c0e281f18a4a32ea0e2c50f008102760e28041021207c404e8701056e488413a8647044e1494906826b1a5607341f187cd02ee1a62135c0410a4a1c04910850f18ca07c4135866f04ea084c02084750e021db49068227038a1bfc5238591070509d6020870124420cbc136c5250a1e2d02135c70124420104197826b0a4a2d12135c7012442071402081f1003609b4135920d0e0248842928d5084d711d415b81090dfe149427f826b0ba61f3c6aa426d8e024884020809d0a4a34ca135c591056e1d7c38f953d0e750716380922103e20cbc191832d00820714337826b17ca2fcc58c8b1c84d7149402041c58a1e30d2020c1f1065a0104610832d06462fd419782c9163d0106196832f038a167437e87c500820cbc19187c3013a2d2c38d8b35056e561c22a8b4c80830cbc19681c50b3a1f140f8826b06460274666866f065a1c04629876b0082182c5554041917622f436e804084d7529400d81f1038a0cbc196859d0f8a09ac3938227039a09b439d87d110ce0fa43ed91c484db320413a8d1e84d7190438091fb0ba609aa0e2c323038a08e69068cd2838b0cb4191832f0a760adc906809d038a363c6ce815d0625084e38d855123bd07c623e81f10426320a038c227056e1934038421383e20cb423e8bed0e0211f410985250eda48343318d4c8427084c0f8847d065e0424597851d192d084e0f8832308fa31620f8c01b013a0cb4191847d065e4c2c0f8877919ae1c346708b390eb61c7408486ff08ea084c66a859310ba1fb43e681cd241a33da109c7270e6a47ec3228cf683e30cb423e81f1181e306a0f8c323065a11f4985801b013a0cbc109823916ba37dc0f8833b10124a543f888bf0f9a07346f58735249e37c211cc32f08fa027400d8323065a4c2c109823916f64f3c113826d1c861c9c39a91fb0c8a38e2136c7230b2614f470d42398e460cbc23e809d00360c8c196930b042611d437f833b0d8a22dc11c826d0b261c145238543044e2d9a136c50f1c2108e619d87270e6a47ec2e9850f08ed084e3808b531b963bb494a91db117e084c6df87270e6a1e4c6db42138676364c38285431b4107c65ae8eed1bed078623a8723263d01ce2898bb88087414487381791f39006e02183570e021db431094fb0cc64834191801b038a14942878d5100e632fa0e2c32d06460cbc3e292c719a5006e021801b0db211cc1ab87010eda1884a7d832d065e483431f809d0646071429287c50f8654143ad85910ed6) (ReplayFast.packedGroup 6 0x69c7f8401da2da42f4838801d22dd1e9683d8fc302e643da167c2cf20e111ae23587958f2a065c0cd8ff08f2b3fec0d0909c88d740cc865819521ed11261cd846a838308e40e0420387ae3c1a0f5c1730f4503de449821d0f7502c6104820f040603dc89b40018012112400087950f4a207c05881eb206d1c6661d88b28db33f2c0bf908685130a2438c41558ef2055434a86d92ac11fb618f909e8db3483442246afa86603cc43483688b6b3b6c0cf8f4689f7050c97443c99f463e640cb8fc285130a2467441558ef222a45fc815507921de436c84fb029e16d227dc6d911521fb42da43c982aa1de44548bf90ed205f436c41558ef20f2427d815302aa0da40a787f888e703e49b2438582f611ca11dc23b1b060e1456742a58d0e0a922a3c6470d5d048e2a3812283cb081c0f2480f8e3e5462403c12f2761167e105859e8787052c5f041e9878607a20dac02b0369141639785048d830d04360480180ee07da3fdcef31db6061c7b947f9a5f60b023f7c31506d11fb63b59372894b407c2528fe503163ffa063c0c723151fa6a64847f95fa2bb42868ad4883b360c1c2841c87130e2423b847e8c5b18b431b843a8fcb039c23747e38d8614649a747dba2de42f4170916c8a3f142428f851b1a311f4e7c7817f20891f467bd817f1fa913de1e6873d09ed1f3e8d691b122f11f3637086e503791f1683d817521ed07ce90683c503e655f22efc6930bbe52ea1eec3dd0a4e14546b047c3a11a05fc7e7479990c2168a2dec5bd220a081c8854793865e50b23c6c1d119251e1ea268cfd28591886310862905051846308817102fa3e7a308d0e902ee3ea2194c32125de0c7218bc4291ddd028e05190eb215e066489340a3865206040c390da801f184400780a3029e13c453086110146053c18b8639022a1dae1958932862f1dac30880a3029e0c5a3b5c0a3029e3adc807466b811619aa308c00f24ce1d8c05187250ed50a260c8818d1fe1028e00780a30f0e1844144878d02ca0c84a4a478d8c220b023c3c00f264e18443c64127824e143c28a8ad88c230d9405186110c3b525c19081648c231a54308800f25d61874a22835e8c23003c1ad9326860b0c148d19112801b184400643dd9aca143c6bd422b81920354811400d84560032144c28901c6162a1afc74502ea1e8a051d2e907ba003c34a80a325d61874a2293a30f0e0d7c1ec43df806e00d47c543dd801e4bac05192610f260f743c6944687bb1a3ca2283dd01b202dc01483df26991e4e9748365001e028c34a84f10c721e4c53095790b151e4e00780a30d2a4bac30e944507b11e361a784388e3342bc89381a3201110e60b282c0880314a42898c9a87b31d140bf876884b3033406791748147003c933825923721a5405183d9063e0f960b2817884b3003c12c8359264d096600786952372499c05183e507b24c9c1ab834f0036499c31886210e4a0ccc12c84012a9a05e2200d5370b561c621ecc62f0c420e0c8ee843908010e0e2c293a280830e0c0208329a13a063487f40a3801e499c310873a801f0f6400780f326ca028c007814f0f1a0c5e27b9383062d0b8e1e48406845743548b382e32301003e11583d90d2a003c30e92fb253d08ae194857f0b020f6411593050b8b1b642dac17b0e890ca600784f0862f0f14203422b801e08ac97440a3814605941ec422b8b0208aa051c3170b020d3c2ad832307b24d44a7980a30aba1c02051d29f2516028c3f580770d2208c42e24317864622ca007c3d902ca0f642da857f0f1a0ca404587250ec60c5418b924302c653ec0809539001e54da194c3d90f1a544c19482788f1b16d42bf878d0c4247849d182788f1b0f64a0781648f0b033c06a80c91efd0af615e80308b974c141b445b587b21c947eb95a480e70d0c03943d98b6a1e142bf83d90b961df43b186990379172e3c283d9029e15fc2c0855b0b6a1e342e5938b0946101a2e5d38f04c61a5494f861d029e13dc80783c52652172c880817122511e363b1872529f61dae31581bc845f4a7c11743d98f0a1604160c76b058205c482b41f3880e198c906840307b20e1a0e1c1c303e504e6097813921811e1627887798036211214cc2991ce112ce77881711db1034606884b28ed705ec160c2c121d505e63c68f570f1a05b40bc8fa28e93437485e869721a9031e34b9192801b45d48b3918121aa40f4063813300191d06843817521f51cd617382e322f90b7e86590b905be4302308d03d21f6065486a403d81c200f22dac7350e82053c30884f109ee156c2c092df079a0f149c7870b201e04440d682d9004a16d48da87490b964cf40b8817d1f411d6e3ad90eb215e065c88e47699f7a3f4434b8fca8eb71d6c87b818b21391d6e0c292da89f301ac03384f88e8b1d14838474986b2098a3a0c61106ca1c2c974461184f21cd490686950e9218449a387a309e216043a04749879215fc16e84f88e8b423c34b90868307060c819474182e21b6239fcd191a0e345c2658d1e8e77478413c4735803609e2386d071091e45c2385c24f2a751c063858ad913122ae229ec53d0e023fec0c4909c8e17261c55d89870a1a2b0a382c01b11651c060c181811fe11bfe0bf817b02ea3e6a2b3c56721dd1bf62f980808db3480488746c587ae4862163c629058d1a66a1a867e8d13101c01483db25e1)) (q (ReplayFast.packedGroup 6 0x23d4199835b06fe1ad494f87a52ba2109cae981f90f2a240c5438a7505e629ca1d3c3a70766136c92e930104fa1d8c05894d30002059447a8333142e0d6c331929f0f4a182403881eb0fca109421383d7045e11ac31e91c9120617e21d3c3b304fa0d6c1d3427d8766136c5fc851f0002534c2b283330ac6198c2bc842104fa1db22bcc5650d8a0cca1d9c0b100020f921c9c00107ca02c4130c075201d07d60f58578816300045ec801d82ca4c8a000c91129a60ccca16839303ea1d8c0b2890f2602497406f8a1706b62fe426d81bb26de517c117929f074e04b43318029004e07e4304808d03b248d4058877b0d1e0e1cad287e5073e418c24883b3003a00043a2400d82ba2bd2000c46b001a08ac000401d82ca25a447d846b04c20072488c363121f10e41c9c3a9065e0f0c80881f502ca09241c98357255a00aca2c8d9104c61fa21d3d4a917050e4e0fa83c306d20d446c88165078640441c941f582ca1594488930124ba0f0c06f8acb09b6243ca16936f28be4bbc15d83d7004e076419987610cc6484c304923501620d6c1d3846b003a18f434981f504c217e2488c90f075210e2487c32f05550e4e29e87e881bb01641c980dc80e301c496e8bfb06722a4a27fc4e50ef104e609c84fe921b0b9c8ae490ba0e605fc7df490987ee51721d3d10d28920e9a483d08d02ea43fa000c00924e600043dd8892920b0ea499147e3a0e205ee0bd910e84d309848b7915304d2408a000d0d3219e3fc400090d48a3f147c3f1490384c20b3a132c6291a8d007600e826520e1205e162916c8b870cbc1d442098b86533201cc20900710ea6807811300ea51aa1cac36d0752205c1ca48f782fa05ec7bb40af81c602ba3bac72911ed0aae3ba82aa92030b84399945491fb092412b863c9107220c63d8515190d220e293850f19351dde5ca8515171d1bf6873817520b519961798c7a888b23cc61843b3888a1bf48d483b32329083610685c303a511161da88fc866f04fc44140dd81ba1ddc33284451a020cdc5ee48fd875e0edc8cd46fd87620ee48cb44e989d613a404045f18be21bf2427c84f1b9123ee5d08bbf052e2e4a47cc3b5028d23de807811326e621ca47ad07321e205cc7df451b8a42146c64348f398262fdc14b8be891e3367c14b8c9491df32dc0e88c6085930e341c782c891db14ac935478d8f1a339a468c8d11be90996132916c8f3319043cc4877a1ce05dc7d340a7814e489405445478bb6151a41fc685285a21dc41f48eb9bf20bcc647440388ba196420148e98e3a322a473cc8b1b160a5c6ec48e5a5d2504499141f183e2333a471cd79052e31d2175c5dd05d5238664e8e1e91bf368c0e88c7a91bb074459547e19bf21f846cb42ff835a0bfa46ccfc302fe41ea2ecc5d91c6d17ce0f785f32a6523565c58d1685ff0bfc3a748378a2a20da3c6c78d1c15234e381874a91a314546eb48cd8a2a2f1241bc527199d151eae288370a8d232e345953291931b6c3a748c7819252cc9be489d8bba3752421c01b0fc50ef61de86b290670a8c419889d03c6174c31088428a5f176c297482b8dee20aa41ec691007d1f5605491f907e6550432c808f811e0ff22d3c5a710791da680882c08e371c8c15c9226853f1a1c14f950e82db1be45b1404380861f547d3816d1f0d18be1979494849b038412694408b3f5254974457b8e363232102c6270c5e1aaa058c59f016244fc102916a818f031c8b741eb8e8a07ac3b441818af6060488c48c59122439c0d290909183030c9d248518402082c8a943c185522f42106c3c1284e0dea058c20d016111be03e807508dd17e64288a868bef17e42fb80809033206489348b5883e1a9c35082728af706042bd4195a05e43cc0ca90c6914b0f1c1bd489b913606144d9489ba1e6063c7fc41818302226a451c2a32969226e2e4909b03264252448c199033e4292447d0eb2012066c88e4181830a0604863488d85c2046a445d1910316436a444d02f218e062488c486181da258a155c6c30556218428a8ce503a23242376c6ed0fcd016602c8cf5155e0d1c62b4887891e422a441c13511050fce07183f3298d220e0a090a2827b04f409890be87e74bbc1f9457ba1d2065c85545798af215ea40fc0e3271915ee96e9317161d15e696e833b11050e4e2228392867f0cfc40f45778af615dc2bc911491070d1c5584133826642a2440c231069a4a922bdd1890af6445a43ec341068e316a43cc297194d085610a81c290cf3db42bc8ef085ff0c0417f4865a31e15e488e4245889e52b47d98631048a543a431d1ab224a15dc890456d8ada449c2bc91ae904b17f4412456d8ada15c489248618a2a3812155c2ab19e5217680281a12155214653d8a75052e29da423c6270c5e1ac23bac5090a421dd2420d0f320f205cc7e0483fa85a029ca63808f086d20f640294950ce1209e65d81d118c91f5e2908c1085570aac717433f867e0d0441340dd97661f5c66240bd81ba02f241cc6832a1d20d634395d48eeb38743ba8e2085c70f1417142ab83a23282000c3a9081a0002153c2a70556020219fcab1067e2a12415c6f918290bfe17f8080904f0d245d048258bea52c4330481f9a022c3c19e8bdc82ab21140aa8365065a4dcc9749305058120660c291908eab06748004265858a44ea130c75504c2099480e47f9834a) (q (ReplayFast.packedGroup 6 0x15442a18af28447152c2a88dd68303464488e818d219505360c082230299048e6b782e51ade048c2a1854b158d0e6664d8e1d052e33ba018c5c1073200c214fc29f09b6107c8af45f39b4233ac4b48297192d177e4718cc88bb31c5c5c245d791be333a13ac275183517265f282971809062e7ce818b1f19171e0ad87f283b3056c0ec45a582b605745554599956a2c4456c8297154d165e3a3817885cb048c1724595868e322a057c15b02ba2ad2024c049015d025e02480968af3012447e457580921f522b8c04911690916024824484a3012412843f380920fca0dec0490379158602495b0838301240e042418092090211cc049047102560248094848f012412342678092099a05ec049017915360248caa8a83012444c453780924bf228fc0490c3d13e6024905c836b01240da44db809253da13fc04904fd131602491e489670124a56408d8092023223bc049242d11b6024943e81fb012407e446380924cea22dc04926cd115e024863c8893012437444398e520bfa20cc0ab083110d64738cde88570d1c64d442995ea214c56944058cb24fea139c0490d0a18a431d827308690db6427896884df09bc1b6439f9c3615146fb43918d821adc35d85e086ff056c0ac8cee82071b1c081436d9bf61514710431795d2150c57b42e59ace154456442b589ea15720f0c1e116250a6615a807284df152c5aa423f9556074454c414d8302053446285c92129088e0c988c484030804111819f0326069c7f942238402226c874819b2009080610082230eaa439a111c18703223fd2100c89b223104a60bc944d025107fe36988c883c32b345748a89154e169458541298a7a04a44ff812a830b0cd40c241a98a6e48ea088c2b5022105be1b3823e82730bc409c414d830e22420a0c68d0be504461a281a8820f150417241038e3e488a041c0c90a99017e19c846c80bb194413740518a9e0782024c14d0892012404183770cfe161422e816e80930174024805f084a014202ecef10092020c1bb81410cfe017c2cb805d0b2a10e42b8810301c6211431781072409017602f805d00924c3c08884288283017c38c411180925262083c0490849017602f80490b2e165402e88670871017618b805f0092020c1bb85950b2e166430081ff07c219fc22d8457020e5364425839f10ce04440a086c310d636ac6b18f5906da0e441c7805d05aa3ba20ffc05f1876219c322405f9876017c8eb81fe80bf017c31586230d5607fe02481ff2219017e024805f0c561654311859729d2088a0ffc0490b2a165c2ec8527040105be04181ff00920dfa02fc58f0dae18ac02f921b0f064bec20287470286475c2c7842b053205bc22f928285330a64093405f8b12163c20287470286017c231842b08e3114c2b4442b809216542cb8601129210aa231c08306ee188c93b85688857515c6ad85251b9910162c791d708090146024842b00a6014402786d70dc616542cb8dbb09f2131450589fd140228142eb85751c7905060a08f0104163c0a202c04901060ddc461837f84024432111c6b10c01080602485950b2e36d402485950b2e36e20ffc4891ed9050610081ff1e310446088882d1dd104fe6d28d651b86365c2658ad880931de404183770c66188c02484050e7504460a0813f1dc5012604183770c66118c27780490222009411180df0b0a0292111c46309de012411194dd26e60dfc34c80e30ed50dfe0a1944d0d3a010419781268093118c238804902ca0c841bf447188c6020c1bb86230b0a12ca024c2230ce2088c272808306ee18ac311926723c2012413c812324ee0f72231c6d70d9e1d3c1b184768447118c238822302dd11c604183770c4611c42bf84b3a3c219fc13c447188e218d425986e50d9e1b5c3a78357063911c623184708967059423184b288ef188c8f086d70c5616542cb86cf0e96163c3a783cb020e4ad43fa827888e31b5c31585950b2e1b3c3a5858f0e9e0f2c083881f0fea4ad2111c2230dae1b3ca6e94330e9d118e04183770b0619fc224cc3b04f110e6361886b0f5110ae03580691589015e02b8834884b07e4196884481bb1a0c06e442186061e6a11ecfc3228208f48b743e9a1fa43648c7918308c645da1f2d4630bde16ea139c42b0d0a109c13986b087674da440342df85be0b8448643a9804a04aa1d3c0f325d10e4e76d81711de50dfe04183772a2654ac33f433f90a20fa20c2c88f031e06147fd43378db61f3213ec5cb258615720b7ce691de205bc76c426186b611aa111c5c7188507e60008323108907d60f59233031e06843e941eb91ee1f420ecc15d1565074e8b187352195025e34f86a5012d04f68188477223504ce0258047212d0396807817881bb1acc9d386b0816322a45fc4071804e076200ec337027a04cc888400d801a2aca000c01d06ca000200ec439000200740728bd8803b000400e824f075100060008363072500060008165016207ac0fc80dd02f2039c1ad929f03a6059403840dd800202c40f581f90446039c06c835b0ac615940b28e350f4a07d40e9839b0892177c06e833e844700040f583e483f307ac05894d300020ccc32b82230ac21594a54835b25d107ae13080b180020594058827d07664c0492e83a703f211c41ad929f0c1201c60f588f500e21e920fcc27d0d060e9c1d984db260202c4a69800102ca) (ReplayFast.packedGroup 6 0xac9b240d38812526c811840f22f205fc7de80d7010d01561f083ed026100562b585830b0a45e48bb81350932039c8b8848907620154263907121de034c4b1801505aa0f841f88131a8c23ef2073c0e720e205d487781370525039e098836f0b0a45dc2c1917901ce15ac0a584f302a20c4429a947921de012c26383b9097a17a48bd415181ce052c08b92e3000904de1fb94608263160c8bc858522ee15ac8b983ad00aa41c4971858322f215ac2c2917722e60eb402a907101a6045c264849921de13f456e40d38346066481190ef2816526c05a830e80ab12647918151034605fc069404ba2ee12248b88143009616242c384c925c6242407890ee8097050c85e804b22ee12442ab813122ea163c1da813725c645cc87780ef00aa1eec0649023031f4e2c078c1771f79012e078804b221e4b8c8778117033216a48bc8557123a567a09bc58322ea0ed426090bd092215ac0a8813720e105462458860826f3c8c0a58dc1097e06b423641318b0604ae065910e81e3050c85e40d382163ef2065c1af0fc605c40be90ef0d5e3ef2025c1af1e46012c2b3859b08c60c4430540c588c63ef2025c04b22f206440c3902321de03e495f8091035e1fbc0b0404b826e45dc0a890ef009615f48ba94bf2046063c97d916e809704dc8bb812b092213048b9814320e200dc06283ad009604c4078848b028d031606980cb018a45d47de881b204503c609584bb0986054487780f11e4608348b6833f041e0c0c8bd830d0892481c18d81c0841b03c495f415182ea04b2095c12b01e306bc07880f9209d04de12e814922f2061c8f690ee826304c409b90bd025b050c838410b88c6408a07bc0f71b3a148c70640f78a224aba06bc15122da051485e815322ee052c838807b01be408c06b91750b0645e424581a309320a7c44982c50f6e44ec3d6807081af01ec2b58145217a054c8bb814b20e2054409680df204608ac1da810b22e60c4c24d80f70b5251841f080d6821745dc838848b076a08ac01b916d217a0024085913b00e21eac3d887b3041a1ed4939884907c213849c682f50b523102038c807058647f41298070841b0ed48b687b10f66208c939884908960cfc10784e10d2a45ec398820c821703b49d082c50215021e0e29071006e037c1158009037616048bb83b506c645b4835835b22760c0c3ed82c50dcd001681190bd037643bc2d480ef010e0d8c1ad916d0fb645bc44687bd0f76200c3d382290b0616048ba9177045650c41da8005274245cc8bd8dc7227508a685e90ef0fb64e748bc4221844216ea0e1c41d0475035e245808280d71a2c92584572256070a034c1b9036e0202029c6a90b1d00f623e8279004701a4035802308ba071c01e87290e7a023402985690b19014e0298366811b19641eb868505760234128941680a7008c034803d0e521cf422e8e4b0ad2161a01ec03d08ba163c029806b0046117420281c701be035c2ab82292a7215bc3fa82a90ae908a62fa9103104a0dcc0a2887a81af014c01e822906cd014e32c845d080a00f42c383a5038e014c122843e80a7117401e858700d215a201ec06b004617fc2fe84ef0e861394034805328da00f415d85691ba5014e03494a500d6008c2ff85fd09de035c27285d308ba1014725853b0ad2014c4e5850d1389014e02983048433013c29e40e18e4a0d644ba406b804617d423040698e4a1a0c4ba83590fe900ce66a8ccd199e2aac2658cc6804700cc011836680cf00a4a2f40238b9a117410284030cb20ff4035802300ce530c1c3406780ce01a4035824c8067173422e8205080619641fe858f09de13b40708069004654dc126803281c3173422e858f09de13b41538205080619641fe80e10c0a0864a6183870052505a173c1a105ce137ca0c45998b32145421445b189ca15642c4450781fa1ffa280c4e5001d0ece361886b00010a7e1d988928453013c4ae4001908a00041918cd0800318ac000405f8e5213fc3a740019b6200041968c1480032b5402f8db100020c24421405f80be00046d98341056e0b0c41585b080bf5354000cfa5045236ac2c9800124a2290c5dd8ad500be358a000cc7d1b1a2b5419c82291b5600046d68c7d056e046414f8b4f278613ac4048bbb255647c42ec86c2853f31f434187630782174c35e829f177508a66cd80011b5a1cac9e98bbb04522b5494f833525d614ac63e82b71f4a057c44b880b10122034955878f0c5e36345218d630a0e0f54280462f823233ec2ec81e31ede1b0a000cfa50002006c8f88db11776538c00091f117760cf456a4001800231f419c8ad48003000463e405f8f82366a000c6c300be2eec15b82f3000236ac2ed931a80030b0c184800125d5017e379904724a21cac6c68c7d1b56164c56a805f1b3518ae3b388448c471d7c61b452f8cda14ba240c4811a62006c1918d2f11aa32e214fc351053d187e0f1828d107913e69b5858e883f2204934841f09f10d161a2871d2b290f1e910845d0fea1c1c23095390d661a04a3283c70052181c03b91f88c03176c26545f9abb2411a275c2290e3e079c5db42e585ca088c58742fd8c22427c402421d835a1ca417e93210e9a13ac33040c98192103410e45c189c6139c2e742859c8e2ada132c2650509136e40c90fe823f469c08f927e873f150c546422384460e7a172c22315ca))))) (q (q (q (ReplayFast.packedGroup 6 0x133a00bc557002d04c634085ef03de4c72097c6f30e22346a00bc39b002d04b615780ea818310f445e88ed0b0d02ce24a86b8811b12cc227808d01820b1a00fc01f016501a600f806880c7007c031412b803e0872018c01f0061047600f85c08237007c21c4117803e0bfa08ac01f0be1042e00f84e8820b007c2fb40ff803e05ba07ec01f06cd03e600f816a81e3007c22c40ef803e157a076c01f06f103ae00f866081cf007c2d740db803e186a06bc01f1041026600f8098818b007c3064081803e1812027c01f0b9d013600f80808043455c212914e803f007c46d850f11ad007e062801f0042058c026804f04c1034e0c69000819f1ca427f932081971a0c22b40c98d0e0992062c487009a0862059c0ff057a0582035d11d21ee061c8c840178e5e1a2c92593492ad6085c1e6801709ce02cc22880811ffa10c406d8846802f01ac61981492692532c34593492496085c0358c3302921d0c06280170c5a016a062c4310c6e14da035d34900d613fca65406b895e1b44345806b08624cac31380c480d721bc368934900d64ff435180c58eda22ca035c6df0da24d24925868b2ac60b741eb865f0876115c13d806a81674d241e6924b042e1cbc345956b09ca49fc273934708a2020421884332386189c0598413272e1b442db40c38e42079c3fe40c1897a09ca05ecc1d0a1e30c2052c53303f243fa043c8e50b1d021624185d50565020e349873680e344740c190f680c71d8432b851e80c34be49b6872d01f9016e28384b92605015623f801b0765012e2129260808f1a0ca07803ba80a00e618f81f880570d940024015840a2daa002c0cb221e005485e8005007243bc0cb802a8073032c8878f230072039c8114039800a032c8878015217a0684015c35b22dd0016065910f002a42f40159177026a011c002803920e2052c1e18bd9243e3ef406080d922ea00d481183b506c60d6c8b6916f0fb600ec94e810f21de00b407588c10236240420483130f7645eca60833f03b500ee16182d9084100e6065910f002a42f40768105006e0014980802b22ee0d8c1ad916d22de1f6c480888d119e45ec3de87b70f76200c3d681e5227600e403a803b00e247f497980290b5500ee065910f06c60d6c00a87db217a03b48b6916f111a1ef440181e5227604147de803b22ea0154811804b059d0156065910f002a42f4076916d22de22343dd87a7010a030c173849f22a6096c9cb404b8196443c0028363002a0d6c3ed925d005645dc85e8f23017a52fc21191790992126454d403b8196443c1b1801506b61f6c8b690bd01da45bc44687bd1006079489d87bb0f4e20440159177120245ec01b8135008e0ed40679273067e06fc01d902302e643bca05825b05ee0d2a01dc0852862127c8b9825b041100e63d380cb221e001492e9301002a42f40159177026a011c90f81bb104245d406080d91f7a0ed48119273010a50c424f833f22e6096c0df82088057032c8878153000a06ec06f8fbd02ee05fc87794dd20e100560a280050376050c00580df059d004661185511869001600290bd025a05d4877817b000a42f4005c0f925f10016095801522ea3c8c002822b04b20312002c56b002a004400291770b0e00ac838800b22ea43bc01c804b01e2052c06f811512660cc41254039876a04d487780ef022e3c8c4b185a900720fbc062403989ba10240c7400ba2ea43bc078849b22e643bc08b80df28ee408c11585a900160f841f5945d22e1002e24d9173093a12441da81350296011c46384090c4a45c4244800b0b7645ec01c913b0076083c8b682d31b8100ee0238135007200ec1da94c500c64b14418881d0e66112c1e88380801701fc0fe839d06d61152002c02b20e2052c00890ef002a45d42b58f230b0245e40bb8fbd01be01548b9806100b61244002800b2899001608b800480170efc1ba864f011250b40528667001501868ba8f23081e042a02dc19901de522442a88570f72208c3d3811d00c2016ca17844720460f84a264055833203bc1d5840b0942522442a88570f72208c064811d2046016ca3a944c80170dbc25e945d078a002c1d0862508b63f8c2f294390e9a232c0a0821480571474008c01522ea045c00891710056408c115805525c641c4069817f1f7a035c0439179061645cc1ee920d0979015600a9175005608ac8118055002245c4023856b081204bc83894dd22ee07142438135076a3ef401a83ef010654c48b981fd077601a2097c409002a45d4015822b204601540089171008e045c2b58f23006e04bc0bf8fbd01be525ca3080d707ea0fec1f08087086e45e48d3863103460eec1b784f308b607f42489531053e12f41db81d522f644ec110881681cf118c0488fbd061e05fc838402b81220c3c8388f23005501560089171002a3c8c9719071091645dc2c083c500aa118ca05949b0d260dc41eb83ff04e101569719071091645dc2c09179002a45d4811822b061645cc008917125c641c42459177078a160400a836f00aa1244a45944e80ab4b8c838848b22ee16048bc9023034600548ba840f0ad6224c3df88130a1e1552008c37725c61c3497190711e460044015c4630525004608b801522ea4b8c838812f01a601541d7803b008e15ac11584472a6220c441781fd0f5e2054403838106fa0b0c2ce81cb002244ec3cf81dd1f7a) (ReplayFast.packedGroup 6 0xcbc6e84111864614546e841078a8a0c92008c10700222a3a083c54b073d03fe07f93cb020d03fe8f88cff01fe330c011810799e647d467740ff81f203fc0838c5a81ff33fca6b855901fd041e6658ab5015a33fc6718723023233bc164810681ff33cc28b8cda81fb1494289813681f309ac5cd40c383d6069c402407d84924ea2037c143037a403c08984cd00fa4af2032d27b0df9017609b81650b4a43c200bc0170d2a01746938065175201bc2408a431a0e2ae405680fd1a4a030c0008467088640f48c3832f22ea0a3c59f40c380ba03f46928323196e01945d48d2700de120455c8a431a0e02b49e8813718c21d5c68f406f84f22ae40328ba9064632dc00d8d230e2a318415c81370a8a11e423486f3065a2ffa032c06f00ca345a037c05d24a2349a032cab900ba349c1a8849100ca0c8c65b8c6102320ce4865814326da13d4094406580ca01746938e17116501962488ab900ba349c8f88d2306a2005c94f8d1f0bb61cfa02ec05d1a46019418f88ee80cb318402e8d230e22005c3378151196e2ae45ff834705ae22dc191806480bb006c69280170cde01bc18f8cb715720d0402e832b167d01be5ff8ab90036349437c801718c20d1c5b140658f16524c6924017802a006c6918d21065a2ffc00b8d1f00ca349c1918cb718c20bcc2fc84ad1751019663080150036348c0e8816c802b005c68f80651a461c4c0378ba9002a349c55c8d3d11724aac63081d1022232dc18f8bfe802b005c68f806f175219e469088b31c46318468b8ab903ce0d0c08c80f9069e32dc15c807301861af4683838d0ba6156c229801481f3348455c8e231a2e005c68f82951a0e203c09b406f802e347c0328d230e263484459806f1a4e0d447118e171a2e2ae46838677071e20cc438813680df31840328d231a4a005c68f867503a232dc18f832117fe2cfc097834715710196459803d1a41005e69080ff157205ac69380651bbe2ffc0378d2302de000407c8ba9026201a400b8d070cf6154c0bd843d18c207448f48cb7117604dc440882907aa10620bdc2a316e234740378d230d02544435a94ed18c21bb469240f980de348c3888ddf09221bcc34085b901f234740bd85d30bde01a40c18d07002f005c2298a2883070d2433e8553015a4d0445d86dd1052375459f9511087a180c20d860f072a16820bdc06f1a461c449a4818281f301bc691871101f2178c0c1416f80de348c0b58d270e2201945ff817b175205bc68e85e32b26060e2828d0682f705ec29f806f1a461bcc31f86571a4a1f9c630417b80de348c20f88ee82df05ac693853f0ad64cfc45d86dd02de1484692416f80ca2ffc32b83970ba637541978b3e82d7019439789a9135a388c00093f927a6290c6168cb717522ae46838d1d035604da032c0651a4e1cac68b8bff00de348c630897527f20cd465b8ab9023217643fb91c729bd01960b58d251a2e11040378d2317fe1a040b78d0708a654449eb8b3f1a3a402c45687f100ca31820b7d0cd116e1e2c8058b3f05522dc48068d1c82d7345c5ff806f0d02195c0b5832f167e05bc35a93d70d560a3468e85d3053605b20b7cab908a6341c33d821302db0c8c65b416b9a2e348c00084f103f206a207fc0fd065a349207ec515026d01be01e80fd1a4e455c19a94d70e12349447f945d0f2e34742f580ff196e05ac5ff8649276a538c0378ba915022cfa0b5c8ff0e4e17ac0d682ed0e9a12c43c091dd0602193a07fc0fd0d36349a07ec16b196e1c2469288ff1ede17ac3408c6128ba1e5c68e86490dea078c1e08b3f01fa0d145d482a3077a220207ecc6101fe2ea411280fd08a6341c44f8ab881fb03f4359858f055e0ab404040ff869a0a8c07f86b282d71c2469288ff28ba1e5c68e86f50d9231820a8cbff056e178455c4137826e05b44224137826e05446d3816f1b4231ec0b58501264905ae0bd8b4d02da36940b4816a826f011c0b6813682a3011c667815102da36940b78da12926304c0b78da10cde011c667832b169a2c6463d416f82f62d340b68da5008e333c5698c7b262a4a54458816f02d2125a0bdc16d008e0cac09b416f804609e40b6c17b02da0cb4609416d808e333c569816502b205b433290f082db0d5c1b190f7030a1e4c2cb416b8ca2011c667822729fa2b4a09bc16b18f5011e0238bb9026e369c191831f064236946098b4d0df219441a28c7a826f04dc191862b1b4904de0238bb9063e0d3c09b829518264a7c6c58d6115a6367c14c8c7a808f0c8c6d2816d1b4e0d4c7b5823103060c845a6816f1b42501444082a3008e492494f855b25162004931416f82da369c8f88da31b160c7c60986f915a61a4480588af115a4a3c41d885b02de385c9f38d610e561f2c6cf4183863e05b46d3872d2ae64cdc8f881f882db2b4c63d81831b420d1c191831f1b4a05b46094183868e08c4343831f069a0c8444082a3169a50b41418211047905ee00d8da282df00046c5835d0e2a14e48e585d30bb6367c6128c7b071a129a0b5cda518261be4667816b1b4e1c742eb833b108a562c01e8da082d73694609816b02de2ee444a880b252a4a3c45894931b421a0c0bd8b4d0782174c3ef8d9f0bc64a4a0bdd00b1b4905be37c82b923e2368c38b82f305de1fdc17481e309522d345c68ad282d70ce45694151914e09b463d41378ab2)) (q (ReplayFast.packedGroup 6 0x5c19782970b921214593407b80c21a0c35a86570d5a0f2c196801b0ec230a40fc92eb229e181c19792fb06b601ec1f980e482130424036c32d00d9042600d88e1026d02f615b889d044e56ba006c32f06460cb400d800d017a483402e81090a1e006c19680bd0292382c1f18b688293006c1918cec8263209c69d40958d0e0252096cc930a1e31fa095c4710ac504a6231853c80e30614038412182860b0208ec50f00b9043634a846e812b08cc04a827f050d03be0bb81751f1503a609481a5034e067c7ef40db876a54c429288f8819709a40b98a7481270a0417d828280c73df43e7896880c300641b2806106b2018c212857f023a024c074814f012e4e3c9c9937304c60c7c2cc409380c20d9400c8063084a15fc06582a3230e4ba47d9809704f1018e15182af01b603bc05b9187004e009404986b900c622ca077c0db0242032c03082ad055e0d94074814f0c9e03bc21981c30c224cb417e40e9819604c206dc0cb00c20ab415783650b1603a497440cb855e0aa4977953b23f20f6c32c80cb00c2036ca5b8365021a20fc3388dd30385043615782a925de54ec8fc83db0cb2032c0308029003210942bf811d07fa54dc9eb83a5087e15a2065c7630195036e0a7893280c30ab41b28019025610942c780db05521a9c22e94c70d4204c4096810d063e0184991413186ca4ba2096c365003204ac212858f05521174a638e83264504ae00c83650b1215b41d9412186b2453a085c01906d1041613783171625040e047832d1b820c8c07e80170206123c7c5817702ca415a081d08302fe3f1a047d36f28be198c0474067a41a07cc033953681ef0c8c197805d0b0e03fc066805d241a56041fb816501ed03fe845817f02ea3f34a4b90fc81ef13642458f8b02ee415a075c3150a79033624589cc816703540668fca804702cc011826e8167048c296852b0166483437840b38022154407e8d3e8023048c2958add0022088c0598ddb0ec2095409b85250901004656e8011016609ba008cadd1bba0c8c00d8cdf1bb20cbc196834101ce184c00840b39bba23a46ee80b305ca2b7407585952b1503ae6ee866f15ba190c1c88cdf0df20c7c00840b3824614b429584530d0a162ca8880b306ca02ec41f8481108e2dac0f6832681cf039c075854b0aa22d62075cb6d0a8a2d82073ca7114d6150c53440e18e4a234a05dc1b703720d9408286b28133196c7a788390ad1017607e80170cc61db436594a5065a4834191813702ca169419780990582415c284836506c605fc1d9800500ba3e8c1e3945f004e077c87682c517ea2a2c13a86bf208e308204cc32d06460cbc0b28dc11209025e19693730b1d02362c181f881033864011c527026d005600a835b22ad0056011869b00361a5400a80ff010232ec29181368103005434d801b0d2a145407f40158046039c8f8801b011a005445981370b621bdc2918c65175634dc2408f130b2211d40408808802b0234011801b0d2a14342888014811b02340118725226a14ac8ab833501ce47c400d8695012e22cc2d88099270202ec6a78c6f10ea005205dc0f70a160f4c1c585910c96321c5e086170c450266240850b1b2d025e01180e723e2006c5e68e0d19363c4c4048591116604dc2d886fb1bb64e04040408d80361c04011c0230ef10066070801881031d7c38d40118ede0042037c34309d501862d98560809f0d6402740538ec60182027c763048100c601281b48033006415782ad06ca0d840298704803302041ac82af055a01bc1b2836100a600c40e382a305c63ecc0278149011a3ecc00c801b0aba015429081e0811b196405d84c50d4204c2040c08106b20d9415782ad06c2014c01881c705524bbc38584b30ee6169a027c659055a013c04c83c52a7216b2040c06f06ca0abc156836100a600c4154801b029e1ce40968099040a24cca1088b280df0d941b087530d52218c352869f055e0ab40298359038e0a8c2a080550206035c97440538102014c3a9403186c20ab4157810b0256071c1b2875301d600c404b8e8302ae04840b1403180360aa4157812b06660d6415682af02161d4c35480eb0d3e527ca518729145604ac01e81c70552006c0a08031011a0d940378178806307fc18e8237046a1ca443987750062070c32e408d811a22ca0bdc65907f9026604c80ef0ea505ce16f81d282df0d0c19c80f882834bbc2ba40ed81da05020b6c19d2065050604c8586801b00340ec815919d904560a0811501021d4a0b5c32d0b8502be1bf80ae82c3053c25141518b8e124c675414d879a0dea057c0af15ed043e06c814b063e043c01282bf26ae02da0a2c15b02b20d1c62a413181121a22097d39f03d1035e06b911d0086050c0978055026206240a2831f1d050516079866b02c202447c04131838a3e52097c0d702fa447206bd2e300871de42128055026204bc0218201260249740a280d7108243dc0ce8fd902e63e02021c05502620534021930124ba0514a3e92f8829b118c3b285311d9504be0978151029a3d04231884082a33b2c23187a4829b06648248eab02e6118c7ca4131828605345ec80d9025f0654094c129033a06647f341299fea068c84a410382060d1c1a18bd482072e441a48ca280e701cc08c854f071e040a089cf991f0606247d54111a6e637042c7406d8a1e1674088806d0a2a) (ReplayFast.packedGroup 6 0x1cac7b581fb03fa0a54396800f013602ac1b28269119a0702055c0ab00e106ee34180610fe905fe396814f09020d3c14a872b0e4a05fc0e18a7d15c62b9c5638add0eb2194411285930cf20f543ce886d2b8a1f7c7078ae4829f053c39681c30a222b720bfc72d1535053e096872d029e14a40bf414f8ca60d3c395872d052a0774294814f038206340dd82250eba1e420eec513191504b6290812c838b1c9401d412d8ad61c9439681ab069e0c84084831f025a1bcc0ee81c5029a07e4a0241c58e561cb40a781c50e4a06ac38785db0cda191caa3951d27ba187c0e0407383ce19e403940c5840606e48ee4023886649140629298801b003428a802284074b8c1ad938f040611ac036420397f216043e482048113080c2038089291908160a593af1b82071c012832b0406567c499955104e100b60a1814b17b2161427193af1b82071c016802500da0cac1ad893308d6023c1c1840727521054acf4201a1ee05dc7e141058286025a069c1a301a502fe11880be801b003408241fd801a2342040c00d010102be00680ae83e700341b641f1801a0e620f7c00d10f907b600694c883d300343f4413f801a04fa0f2c00d1105078e006851a83c300343bb41df801a1f820eec00d11d5076e00687d683b3003420041d5801a1c020e9c00d07b9074600688b2839b003471541cb801a4bb20e4c00d1ced071e0068278838b003464741c3801a2ba20e0c00d179106fe0068cca837700346b641b5801a2b320d9c00d151106be0068aa6835700346fc41a9801a2c420cec00d1a0506560068e2c831f003457b418d801a376a0c4c00d1941061e0068b12830b00345ca4183801a32ca0bfc00d1bc905d60068ab482df0034585416b801a39120b1c00d195d05760068bde82b700346c04159801a2f4a0abc00d161905460068be2829f00346f9414d801a37d20a4c00d1b0904ee0068bda827300347204131801a0cca096c00d184d049e0068ac2823b00346374109801a2d7a083c00d14dd040e006866881ff003458240fd801a373207bc00d1b9103d60068dc281df003423d40e58af64fda035c06b09b6064c0cf90ea81b7003415540d582a60532066c00d2a85026e92384f8806f52fca4d858e8013155c2b5803700da026c05585830b0202ac30e80ab0016526c00481650922143c06686d906c6242c09c8365064200143c280ff04160f7c47c40cd863e4a72055d2fb019a13ec97483110ab9026e03680370aae02ac04d92fb019a13ec472855d297e163a066d38b04f9026e006809b01561564710806d006e003494e92fb0c3a10ac46c40aba65a00da04dc03702ca149c0234037801a049c01b8557013602ac066932302ee0d6c1e440cda646025c0a58ffb2aca567a055d3230156098204dd38b08d60d6c29e40378aae15ac090858300da050c0908365000a130425a84910e820d6c1b187c5012e4e2c01b817503363f7201bc00901aa43f482b90f121f23fec01b813b0416103406d409781de415c0bf8fa2811f3b6c0bb8e6a80db003409340118ede0042033c00d1c8a21e466a4013908a0036006801280bb0b340ff401b8e4a17ca006c11d0019005e06688872339003602e801b001a0cbc036920d0646005c0b2871100ce2ab46738b37011e163c67584d301ea0bac9bb80e5030a0a340e481930f264422047c32300c20f1c0f84067801a005c388832f241a019c3a88aef23a60d0494a88bf05ae13447048d730cae01847a74067802e00340e8806706822a72033c05d00da019c04b92e880cf01b400d800d00ba005c072832302ca0cbc0b5809b00ce03f40328b41011e2d9a072d47b0ba1026e191816500360cbc0368097065a03f40328c2f1802023e1ac83c680cf193411386ef039a0adc9e1880b10121f643f882430596026c37f405d865e01b402e8067011e101c081405d8646006c197920d001a005c1b2878d01ee03f4098832d078e111409b805d01c903de46e8b3680db01b42c1832302ca0b040b5932281cb3824675815101c901b61918165065a01b4160858501ed03b62c58587108e08140a980ec812b15c4923809528e500462a8854b002103d600b832301ea003419186410bba1bbc246888510b20cb419785a317ee073459b40f990fe4a84a0340c1871e02b48154051a6b6014205ec17325b90296052888b224d02960d28193215d027600583f90b1101ee15c833908f218640838479109901b69b98dc10b11004e1918165003601b4009813680db01b4006801706461464196801b00f501b6191800d002e015400d823f0a0610a202ec5dd0cde1bcc44e81cd10be03043cc401781fa0c8c00b806d241a027402e407b82b60292036c00d00da0a5c02e406da41a04b200bc323002e01ec0368cf080f70cb403d80bd19761d7400686ef0b221dc4628871701f212ac94f82950902335465a8479273606ca07ccbf318a20bcc38b87710eba1bbc2c8833506a203e4554841719aa4f44240811908f24cbc2ec40bd80f62fcc006801b03f22aa43b88c5125d649840b782f319aa105c07c407b865a167403d800d24420cbc365805d208e03e42878ceb17ee0a4459b40178646003400d8109002e0cb4197805d017a054428780e5985e1f1c5b340bd852e03942878b2b017a23ca072c15902ba10a200bc59d00f6195c03086830d5a174c196800d0036))) (q (q (ReplayFast.packedGroup 6 0x13fc02f87530dd6174c4bd922d0919000602a80010e621092000c055000247c4212400186b24a7c1468001003252a40258007150e2a9458483cf1565001e157836500ee228c05b83a90eb5000602a8001084a0d6494f805506c20d94035815504ba001c05e40278aba4d440384001804e149c000402786b24a7c3b1876f06c20d9401380370d86042ca7d91f10e4a06543478159009e05540ad865526421d4c0568703043e510c16d82b108ee093c0f540378ede009c1ac8365006e0a8c9bf91f10072058c4b4819d067205544324037806e01bc00c804b033901be1ac929f00aa0d841b2842529f61a3c03584ff02aa02fa035c72500dd00de3b7802706b24a7c02a836106ca00dc21294fb0e4a1a3c027806b02760554037c17f10c501ae392929f067a01ac27f81550746053409c80c1029101ae0bf8576806f4a7c00c94a9006e05ac0ae806f02c501561b2807d06b201ec035805480fb01f4030815503b501f61b2856c80f70d641b2807b00aa019c183407b86b20d940398054805b00b400684ff0161016e0cb90da805b00349b84011a32241040d090da801b16042c28365001a03b405d81c708060aec0bd938b03a612f4182400d8022160401680c502ca01b4011800f001a241a016c011037216042c2836500b605940e3806d004600b41af8097120e03541ad807d0142024c3e280b7033e01a60d38ffa80b700440dc816500da008c0168011026206b42718069037216042c283650052025c483821b06b650b4370805b01d1008e040850f0a2a03da008c15300f6004427283650eca06e42c2836300461acc05d80d501de016c1ad807e80470d8c0088365064206e42c0858506b6008c01480d500fe12dc00583e70652041203fc17303c900a604d83d88047011c040850f01ed00462c080c500461f0c2c0815306ca16140dc80c506b6008c04b924306324db4190807f06c6048c073802905ca0f6400283cd06f60a3ca948173172e004453a4029837203b404a8b6a80470d6c1908765037216042c2949528be118c977823500520094011944f020e0c14048409ba92a0d7a04ac061036e0f943594027830e0254052928f013606cc03f8175035e009c9e693d125d602440e1852b031e0f5405780f8804f06bc0138157013606cc339816f019a1c84ae294e10b7e06a407f85d30a020382052c09b0366202c0f6805500fe05d4057887f035d026e04a83510035009e04a818f0d06009c3fa8513024d025602a8509031d02460da8515159101fe1a7801a80f70c7c8074073814a0602033c09124ad011e2938515008d015e1ac800480a306b402d404b81964fe201bc1ab0a2a3762013c3590037006c039925b253e0a543b182a300fe015c04d8583012a51cc0b38621004e506a019c7a3032e1d2200dc06d00e64dfc025870f24b61a44a7d929f09560a540a7801b001e00dc01981df00a2019c09f80f50bb603f2033c06700f6067496781be80f7057c87b90fd067213540b1405183e204da019c1c9006604dc21a81690bbe11d403d80ab1932384c15c8050815704dc96788f080f733549678cec806701ec019850d19b100ce66a85db0a1a00ca03dc15f21ee0ce42868c81190a31cc3008c7880370724387896925ba07cc989801b01560a5c03d8d928157143466b407f80e61a4494f829500f201fc05c822e813701cc34894fb253e1ac406e86b3042e1882039c4ab052a01cc4ba809b029e04943f5936b0eb5026e039868300c202aa039c07301364a7c255829502124b72039c09b253e12ac14a81c1038a01cc28a814880e701cc28a8138838b145409d407383fa01cc96e41c1813614540ab41bb8a2a3192084c10915e505fe3a9874f0796474204dc06d0956003c14a809b253e041c03b84f502fe3dac1b281fb04d207841b1817282ff12ac007829501360594083414f8956041c0258164825b4b0c93a92be8213375c5e58d7700e6384205fc0bf0299032e1a7804a817f4b740ab813b029201cc09c40ab8fea075203bc2b500e1012e05582f10072012c05f8365052a0c6403b87eb0e5a13d43958f6b03f605cc13481e0817f00e414a804b063201dc3f5872d09ea157405f407780720a54395869100ed02ae0258039052a1cac0658691046201de03b8f6b0155032e01c82950e5a13d43f580cb0aba0d8c8be902903424302065c039052a1fac395872d017e04247b581fa817f1cb427a83210e561c9418f80cb017e0da40d78aa515460a34030852f25b9032ea198f390b3d012e01c82950e561c9439686db0ec654fc18e804b0c5218c411691c9020e0c7c084812126464bbc2a08f39019504261b2936d06c6032a083c07100774db423540398e4a0ecc01c810700761c940f48539084a46ba01cc03900761c9426b852102c5041e01c872d001e071496e40398a4200e205fc7ef000e05ca01cc0bf0e4a00e205fd40506420d3c01d92610e561c9439686cb017e14e408c81b1020e0d0c09d815d001e135c86b80532245041e36590c700a6446205fc157035205bc08385470365012e05f87eb063900ee01d872d0642042428a8b5880771cac36d834f00761a44118953f00960a54a798077015707dc145407780ee0a84ab6404b80761c94025403b825a1cac392872d015632343618de1178e01541a187dd0076378a055c72d029e12040bf81bb069e) (ReplayFast.packedGroup 6 0x2e1ad800180260044005800f001213d4000806106ca52d4056802f296e1fb40fa4001815a003c005800909ea00743b2831f000201d40dc909f25d2118ca898085094a005c02f8054802f544c0dc80790b963ce49c880f080030c7c007800b001213d400892cb292a000406181f48003003ca4a8001253a2362008c00b001e0004027876504620c7c056801d0022005c0db81b92a5201240508f6b010600c41334017801e0c7c005800909ea00043b2801700ea427c97484630191005e007831f002202b40009495018648ca008c0ad0051002e0058071001d002e00780010eca002c231831111b1002e005800f8002003c23580110eca118c08780bf10ed00463b28016801f004c015814300024db4032400180da00040278309008e015a000c00f053a0d9418f8231066a00040968011009600a4015c00900310006007829d06ca01b418f8335000200a400c8263001200da014c365296e00a400e808680530d9403b40018002003e0078012802313d49ae400f8052004400c8335001e019c01f400f815a00a4008801900b601b419a800f028600aa014c00900220cd401c800f00d600da008c335001a00ec7b58011005100ee00683350462031400c80690076526a03bc06d00e30274039406b8eca030201fc07300d900de118804f00320c8418e942d0ad24ba421383370b1d00ce01b806280530c7c19a83211ed601b411880c506ca013c3b28425011a02840db81b90d26020c133803f016a00c40318029061e00ca018c8a5174a0dec04485e700d600c2007c06d066a003a02dc06d066a50b4239800f801e01b40278083014202f202bc05b02a20d0c0c14011869a08c40db836506c606e43a981ff022a0c745d295288017002c008401d8b0601c400e92e90116038c022d1fd003f0c54aa68003003e0d5c12f401d801201c418a954d28ce000c03694bf0afe160c0a194330cd60b6402b811301a20a3400e80450ad600d40be85bd207e2d1c88490090bf6447c1d681cf028e1e84292809e80e352fc2c180ad2a564ba403681430ab901be075802680d301b4008c0110ff240cc0d190ca80b70d241a3818480b304840949322809b059400c4015809e0052020c1d90376047200ac0150136006c03b876302ca00643be835b02ca01040de92e9015a18e405840418b1e01bc03880a5264500c603f807d0099009600780c6803301041ad801900da00940cf819900b200c423190cb02861e92018c01900da00940cf816c804b01041ad802500b2050c01884630cb900c600c808f00d9009600c806d00b6032c8c84019a1fe01b406580190f1243da00cc06d0196006487b806921fd006606580410032000c0d6805902860d9400981b900724be401280fb0062567c08f81c68033006411880c480b30164065c35b008101663b2876300da01647a08ed5028a0a1202cc5b500d9010603687fb00261624036805900820144009858b0ffe009405681c708be47e447240598196050c02c40cb88c64ba2051c46302f10166051806c801f003c02c40c9870a447202cc0591fce064485240c7817a2222062c00b24ea4be2061d0b3253a1fba060c06d0aba118c1d3927c80bf1a5c02f40ad865602b205ec27710b902b61908002806f1d2401b81a50093031c031402b818648ca001c1650005003e02c8193034e3f82001c003001e02f4036802b08c61da4020402b8ff601b2007c0bd000604c4124824f04ae0304004800f014200ac08882c0801f1d8c00d877f009202b4007858e818302f4001806d018240440628763025103160368129084a14ac03686d50dbe104405084ff099a10b445540c180060b0205fc17d02e2062a05ec0032645023e8c8819b2081000e0018012802f118c04b4003802e000c0068587000601b46e081c7089a4dac9c581d30cba15242a99261039604da00bc02d011e005c009408f80da404413040178006161c0368097025e161c0e3844d03a6241c00b8549026d00ee2c3802b889a071a001c06d017a00241ad803b017a0d6c00d80a1026202fc0db81b906ca160c2c0836300da50942178003202204141af82491b221e1c4528282800710bc1ad802b000615e476d8f47032e3aea001c42d0812023c1e482010166091c0bb909d21f243b487890fd05c2081c00140bf86ca00242c18098817b1de40fc40a18aca00242b4407b80c201ec050402382f6008a01ec03d004502ee0958022802b005401140998132008a02ac05500450086010802281730324011406180c2008a05bcd7f004502c60a08022815f211c01140adaa1e008a017c695005d02ae1528022814b153401140a18fea008a04dce230045025624a802281273ecc01140918576008a040c6950c1101fe2f7802280fb17b4011407b8d0a008a03bc683004501c622e802280df1194011406b8d2a040a031c6b30045017e1c4813c80b30694069402180360082023c047106d015603085cc809f0d3c021404b80020da2021c01b002500e69f78614806f1acc3a980628033036497c8025016d001e366805f0821000600380010399001e003836506b207a4000801903de148402c4019a23a06c400c400780c201542128321063e07a402a836106b20d942958007036244741a381e2800f0a3400c834703122cb45f592dd0df21944337800701c9006688e804301ae4c1491840078c86)) (q (ReplayFast.packedGroup 4 0x3c005858f29ba0012005c00500da002c0b24005800e0034007806d0052002c00182c306ca0014004936d0b0202b41ad836304c2006c1f4942d014202cc1e4842d006a05dc87c8133213a43ec87b90f1075604d44504017801e1712006c00f000e162c0068586801f001c036800f0b06002c026400f80da001c0078589003a00a2007c0070afe013400c809d002e003ca0840178eca4ba400c806d08c6022c07180450049003e003857f009a1d9400c83150055001e003800f002e10941ad9447005a043490f402d802e001c212800f009e4bac1ad836506c6055400181ad00da49749808053010200ca00bc06d001e002c00380da801f003c0368011000e109427d92e9051201cc07989f4801f00442d9806d000e118c212830703ae0a22003c0310032003c003802f24ba00b400b80d90236158a017c031002300a4036400f806200643b1804f02aa010c001803706b60be4a5182d10021001e0178039000e4ba40678016800f00c400c802f02aa1ca403681430e8e528c003800f002e14f201cc02f02aa1ca403680310052497400b80df022d00be018802e806f013c392800f000500c60b28001862a0002017c563003100ae036858900a201ca014c39300b1005e0568131001601b2008c06d014614f2000c00100d9003e0d6805d0891) (q (ReplayFast.packedGroup 3 0xd6c01080a10031001600280070786000c00a80070296001400c83650ae60024005807b0ad1002e00180190012037c04c80a8800f001400180130032002401e8007015a002c0018061015e163c18f81610046029a005c14300da001400980ad285a098c00180070032002400a8355016e025405c8063015242c405580a0800f00640048003002a02ea002c003000a024c00c801300060054050400583a20064004814300da00147cc81772139001602081190902144c294818c8007001c007800d001201b400285b309ea002c2c7801b25d24c140458463002e009c0378869003e000c080906b047201d427b401b800e) (ReplayFast.packedGroup 0 0x102ca000a000c001000702b400280970022000c030936f0122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31018 : (runProg 6 (evenMask 217) (s31018,get4 s31018 0) p31018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z6937,(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z4600,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,(R Z5355 u109 109),Z1973,Z1973⟩,⟨Z2713,(R Z5820 u109 109),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z174 68),Z3826,Z7150,(R u68 Z174 68)⟩,⟨Z1176,(R Z4930 u79 79),Z1176,Z1176⟩,⟨(R u46 Z2137 46),(R (R Z5468 u91 91) u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2833 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R (R Z7397 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1436,(R Z5042 u79 79),Z1436,Z1436⟩,⟨Z2321,Z5583,Z2321,Z2321⟩,⟨(R u121 Z2973 121),Z6402,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z706,(R Z4364 u91 91),(R (R Z7722 u64 64) u128 128),Z706⟩,⟨Z1738,(R Z5198 u106 106),Z1738,Z1738⟩,⟨Z2487,Z5736,Z2487,Z2487⟩,⟨(R Z3258 u128 128),Z6722,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z6980,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z4644 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2008,(R Z5381 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2737 117),(R Z5837 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z264,Z3864,Z7190,Z264⟩,⟨(R u96 Z1213 96),(R (R Z4960 u79 79) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,(R Z5492 u91 91),Z2207,Z2207⟩,⟨Z2895,Z6172,Z2895,Z2895⟩⟩,⟨⟨Z523,Z4226,(R (R Z7478 u64 64) u128 128),Z523⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5080 u109 109),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5668 u106 106),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3014 57),(R (R Z6490 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z722,Z4414,Z7821,Z722⟩,⟨Z1815,Z5231,Z1815,Z1815⟩,⟨Z2581,(R (R Z5764 u106 106) u109 109),Z2581,Z2581⟩,⟨Z3375,Z6777,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R (R Z7035 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),Z4686,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2035,Z5405,Z2035,Z2035⟩,⟨(R u53 Z2754 53),Z5864,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z3915 u91 91),(R (R Z7247 u64 64) u128 128),Z334⟩,⟨(R Z1282 u91 91),(R Z4998 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,Z5528,Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z6238,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4278,(R (R Z7538 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1569,(R Z5130 u109 109),Z1569,Z1569⟩,⟨Z2412,Z5687,Z2412,Z2412⟩,⟨Z3088,Z6592,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z845 65),Z4510,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z5275 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,(R Z5780 u106 106),Z2639,Z2639⟩,⟨Z3462,Z6853,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,Z7082,(R u4 Z156 4)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨Z2072,(R (R Z5444 u91 91) u106 106),Z2072,Z2072⟩,⟨(R u117 Z2786 117),Z6006,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4102 u79 79),Z7294,(R u68 Z372 68)⟩,⟨Z1347,(R Z5023 u79 79),Z1347,Z1347⟩,⟨Z2268,Z5555,Z2268,Z2268⟩,⟨(R u121 Z2941 121),Z6302,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4334 u91 91),Z7603,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5164,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5709 u106 106) u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6666,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z916,(R (R Z4558 u106 106) u109 109),Z916,Z916⟩,⟨Z1924,Z5311,Z1924,Z1924⟩,⟨Z2681,Z5797,Z2681,Z2681⟩,⟨Z3539,Z6902,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R (R Z6945 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z4610,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,(R Z5363 u106 106),Z1977,Z1977⟩,⟨Z2717,(R Z5824 u109 109),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z202 65),Z3830,Z7165,(R u65 Z202 65)⟩,⟨Z1180,(R Z4935 u79 79),Z1180,Z1180⟩,⟨(R u46 Z2147 46),(R (R Z5472 u91 91) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2843 117),Z6110,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4182,(R (R Z7410 u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1447,(R Z5048 u79 79),Z1447,Z1447⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5655 u109 109),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z2979 121),Z6418,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z710,(R Z4368 u91 91),Z7782,Z710⟩,⟨(R Z1763 u106 106),Z5207,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5752,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3263,Z6745,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R (R Z6991 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4652,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2014,Z5389,Z2014,Z2014⟩,⟨(R u117 Z2741 117),Z5845,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3874,Z7197,(R Z280 u78 78)⟩,⟨(R u96 Z1223 96),(R Z4967 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2215,(R Z5502 u91 91),Z2215,Z2215⟩,⟨Z2904,Z6182,Z2904,Z2904⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4238,(R (R Z7488 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u94 Z1535 94),(R (R Z5092 u91 91) u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5672 u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u121 Z3028 121),Z6506,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z728,(R Z4473 u106 106),Z7835,Z728⟩,⟨(R u4 Z1822 4),(R Z5248 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,(R Z5768 u106 106),Z2601,Z2601⟩,⟨Z3390,Z6790,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,Z7044,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 Z1110 94),Z4694,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2055,Z5411,Z2055,Z2055⟩,⟨(R u53 Z2758 53),Z5868,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4054 u79 79),Z7263,(R u4 Z341 4)⟩,⟨(R Z1311 u30 30),(R (R Z5004 u79 79) u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2237,(R Z5534 u109 109),Z2237,Z2237⟩,⟨(R u57 Z2929 57),Z6258,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4291,(R (R Z7556 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1573,Z5141,Z1573,Z1573⟩,⟨Z2416,Z5692,Z2416,Z2416⟩,⟨Z3098,Z6602,Z3098,Z3098⟩⟩,⟨⟨Z864,(R Z4522 u109 109),Z864,Z864⟩,⟨(R u68 Z1862 68),Z5283,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R Z5784 u106 106),Z2660,Z2660⟩,⟨Z3491,Z6867,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R (R Z7094 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1146,(R Z4912 u79 79),Z1146,Z1146⟩,⟨Z2078,(R Z5448 u91 91),Z2078,Z2078⟩,⟨Z2805,(R (R Z6026 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z379 68),(R Z4116 u79 79),Z7304,(R u68 Z379 68)⟩,⟨Z1363,(R Z5027 u79 79),Z1363,Z1363⟩,⟨Z2276,(R Z5561 u109 109),Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6330,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4341 u91 91),(R (R Z7632 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5169 u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5718,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6682,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z938,(R Z4570 u106 106),Z938,Z938⟩,⟨(R u46 Z1933 46),(R (R Z5319 u91 91) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2696,Z5802,Z2696,Z2696⟩,⟨Z3547,Z6910,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,Z6952,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4616,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,(R Z5373 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2725 53),(R Z5828 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,Z7173,(R u65 Z212 65)⟩,⟨Z1189,(R Z4945 u79 79),Z1189,Z1189⟩,⟨Z2189,(R (R Z5481 u91 91) u109 109),Z2189,Z2189⟩,⟨(R u117 Z2847 117),Z6142,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4196 u91 91),Z7439,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),(R Z5054 u79 79),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u46 Z2356 46),Z5659,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3000 57),Z6438,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z714,Z4386,(R (R Z7795 u64 64) u128 128),Z714⟩,⟨Z1787,(R Z5215 u91 91),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5756 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3339,Z6750,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7007,(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4666,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2024,(R Z5394 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2745 117),Z5855,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z303,Z3879,Z7202,Z303⟩,⟨Z1231,(R Z4975 u79 79),Z1231,Z1231⟩,⟨Z2220,(R Z5507 u91 91),Z2220,Z2220⟩,⟨(R Z2909 u128 128),Z6222,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4250,Z7495,(R u4 Z551 4)⟩,⟨(R u94 Z1544 94),(R Z5101 u91 91),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2404,Z5678,Z2404,Z2404⟩,⟨Z3052,(R (R Z6529 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z762 14),(R Z4482 u109 109),(R (R Z7852 u64 64) u128 128),(R u14 Z762 14)⟩,⟨(R u4 Z1833 4),Z5254,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,(R Z5772 u106 106),Z2608,Z2608⟩,⟨Z3417,(R (R Z6805 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,Z7059,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨Z2061,(R Z5419 u91 91),Z2061,Z2061⟩,⟨(R u53 Z2762 53),Z5958,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4066 u79 79),Z7276,(R u4 Z351 4)⟩,⟨(R u94 Z1326 94),(R (R Z5012 u79 79) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2241,(R Z5544 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z6274,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4303,Z7576,(R u68 Z589 68)⟩,⟨(R u96 Z1588 96),(R Z5151 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2420,Z5697,Z2420,Z2420⟩,⟨Z3102,Z6630,Z3102,Z3102⟩⟩,⟨⟨Z887,Z4530,Z887,Z887⟩,⟨(R u53 Z1874 53),Z5292,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,(R Z5788 u106 106),Z2665,Z2665⟩,⟨Z3505,(R (R Z6883 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3791,(R (R Z7117 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1156,(R Z4920 u79 79),Z1156,Z1156⟩,⟨Z2082,(R Z5453 u91 91),Z2082,Z2082⟩,⟨(R u53 Z2809 53),Z6038,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4130 u91 91),(R (R Z7352 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1394,(R (R Z5031 u79 79) u109 109),Z1394,Z1394⟩,⟨(R Z2289 u106 106),(R Z5565 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2949 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4346 u91 91),(R (R Z7666 u64 64) u128 128),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u65 Z1692 65),Z5173,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2458 46),(R Z5725 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3232 u64 64),Z6702,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z956,(R Z4582 u106 106),Z956,Z956⟩,⟨(R u46 Z1942 46),(R Z5326 u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2700,Z5807,Z2700,Z2700⟩,⟨Z3566,(R (R Z6916 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z6965,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4630 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,(R Z5377 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2731 53),(R Z5833 u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,Z7183,(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z4956 u79 79) u91 91) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2196,(R (R Z5485 u91 91) u109 109),Z2196,Z2196⟩,⟨(R Z2880 u64 64),Z6162,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z512,(R Z4214 u106 106),Z7458,Z512⟩,⟨(R u94 Z1481 94),Z5066,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u46 Z2360 46),(R (R Z5664 u106 106) u109 109),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3010 57),Z6450,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z718,Z4400,(R (R Z7807 u64 64) u128 128),Z718⟩,⟨Z1802,Z5223,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5760 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R (R Z6763 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,Z7020,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨Z2028,Z5398,Z2028,Z2028⟩,⟨(R u117 Z2750 117),Z5859,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3883,(R (R Z7226 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z4992 u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z5523,Z2225,Z2225⟩,⟨(R u57 Z2917 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4266,Z7510,(R u4 Z560 4)⟩,⟨Z1565,Z5111,Z1565,Z1565⟩,⟨Z2408,(R Z5683 u109 109),Z2408,Z2408⟩,⟨(R Z3075 u64 64),Z6581,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4498,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),(R (R Z5269 u106 106) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z5776 u106 106),Z2613,Z2613⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3756,Z7070,(R u4 Z147 4)⟩,⟨Z1125,Z4722,Z1125,Z1125⟩,⟨Z2067,(R Z5427 u91 91),Z2067,Z2067⟩,⟨(R u117 Z2782 117),Z5974,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4090 u79 79) u109 109),(R (R Z7286 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u94 Z1331 94),(R (R Z5019 u79 79) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2254,(R Z5548 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2937 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4322 u91 91),Z7585,(R u14 Z602 14)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5157 u109 109),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2433,Z5704,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6650 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z911,Z4543,Z911,Z911⟩,⟨(R u117 Z1903 117),Z5306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2670,(R Z5793 u109 109),Z2670,Z2670⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,Z7142,(R u68 Z170 68)⟩,⟨Z1165,(R Z4925 u79 79),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R (R Z5464 u91 91) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2819 53),Z6046,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4150 u106 106),(R (R Z7382 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),(R (R Z5035 u79 79) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2293,Z5576,Z2293,Z2293⟩,⟨(R u57 Z2953 57),Z6366,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4358 u91 91),(R (R Z7686 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1726,Z5187,Z1726,Z1726⟩,⟨(R u46 Z2467 46),(R Z5729 u109 109),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3237,Z6715,Z3237,Z3237⟩⟩,⟨⟨(R Z968 u91 91),(R Z4590 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1966,Z5333,Z1966,Z1966⟩,⟨Z2705,Z5814,Z2705,Z2705⟩,⟨Z3575,Z6929,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,Z6940,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z4602,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1974 u110 110),Z5356,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2714,(R Z5821 u109 109),Z2714,Z2714⟩⟩,⟨⟨Z175,Z3827,(R (R Z7151 u64 64) u128 128),Z175⟩,⟨Z1177,(R Z4931 u79 79),Z1177,Z1177⟩,⟨Z2138,(R (R Z5469 u91 91) u106 106),Z2138,Z2138⟩,⟨(R u117 Z2834 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,Z4170,Z7398,Z436⟩,⟨(R u96 Z1438 96),(R Z5044 u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2349 46),Z5584,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2974 121),Z6406,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z707,(R Z4365 u91 91),(R (R Z7726 u64 64) u128 128),Z707⟩,⟨(R Z1760 u106 106),(R Z5200 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2489,Z5737,Z2489,Z2489⟩,⟨(R Z3259 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R (R Z6981 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1023,(R Z4646 u109 109),Z1023,Z1023⟩,⟨Z2010,(R Z5382 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2738 117),Z5838,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3866,Z7191,(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),(R (R Z4961 u79 79) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2210,(R Z5493 u91 91),Z2210,Z2210⟩,⟨Z2897,Z6174,Z2897,Z2897⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4230,Z7480,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5081,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u46 Z2365 46),(R Z5669 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z3015 57),(R (R Z6492 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z723,Z4416,(R (R Z7822 u64 64) u128 128),Z723⟩,⟨Z1816,Z5233,Z1816,Z1816⟩,⟨Z2582,(R (R Z5765 u106 106) u109 109),Z2582,Z2582⟩,⟨Z3382,(R (R Z6778 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R (R Z7036 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),Z4688,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2038,Z5407,Z2038,Z2038⟩,⟨(R u53 Z2755 53),Z5865,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3935 u106 106),Z7259,(R u4 Z335 4)⟩,⟨Z1288,(R Z5000 u79 79),Z1288,Z1288⟩,⟨Z2234,Z5530,Z2234,Z2234⟩,⟨(R u57 Z2926 57),Z6242,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4282 u109 109),Z7544,(R u68 Z574 68)⟩,⟨Z1570,Z5131,Z1570,Z1570⟩,⟨Z2413,Z5688,Z2413,Z2413⟩,⟨Z3092,Z6594,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z849 65),(R Z4514 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R Z5276 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z5781 u106 106),Z2649,Z2649⟩,⟨Z3465,(R (R Z6855 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,Z7087,(R u4 Z158 4)⟩,⟨Z1135,(R Z4904 u79 79),Z1135,Z1135⟩,⟨Z2073,(R Z5445 u91 91),Z2073,Z2073⟩,⟨(R u117 Z2787 117),Z6010,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4106 u79 79),Z7295,(R u68 Z373 68)⟩,⟨Z1349,(R Z5024 u79 79),Z1349,Z1349⟩,⟨Z2273,Z5557,Z2273,Z2273⟩,⟨(R u121 Z2942 121),Z6306,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4336 u91 91),(R (R Z7604 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5165 u109 109),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5710 u106 106),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z917,(R Z4562 u106 106),Z917,Z917⟩,⟨Z1928,Z5312,Z1928,Z1928⟩,⟨Z2693,Z5798,Z2693,Z2693⟩,⟨Z3540,Z6903,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z6946,(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z4612,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,(R Z5365 u109 109),Z1982,Z1982⟩,⟨Z2718,(R Z5825 u109 109),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R (R Z7166 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1181,(R (R Z4942 u79 79) u106 106),Z1181,Z1181⟩,⟨(R u46 Z2149 46),(R (R Z5473 u91 91) u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2844 117),Z6114,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z464,Z4186,Z7423,Z464⟩,⟨(R Z1469 u30 30),(R Z5049 u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u46 Z2353 46),Z5656,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z2981 121),Z6422,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4374,(R (R Z7786 u64 64) u128 128),Z711⟩,⟨(R Z1764 u106 106),(R Z5210 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5753 u106 106) u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3331,(R (R Z6747 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7002,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z4654,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2018,(R Z5390 u109 109),Z2018,Z2018⟩,⟨(R u117 Z2742 117),Z5846,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3875,Z7199,Z281⟩,⟨Z1224,(R (R Z4969 u79 79) u106 106),Z1224,Z1224⟩,⟨Z2216,(R Z5504 u91 91),Z2216,Z2216⟩,⟨(R Z2906 u128 128),Z6200,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4242,Z7490,(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z5094 u91 91) u109 109),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2401,Z5674,Z2401,Z2401⟩,⟨(R u121 Z3036 121),Z6514,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z729,(R Z4474 u106 106),(R (R Z7836 u64 64) u128 128),Z729⟩,⟨(R u4 Z1825 4),(R Z5250 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,(R Z5769 u106 106),Z2602,Z2602⟩,⟨Z3412,(R (R Z6792 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,Z7048,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u94 Z1113 94),Z4698,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2056,Z5412,Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z5869,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4058 u79 79),(R (R Z7264 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1313 u30 30),(R Z5005 u79 79),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2238,Z5540,Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z6260,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4294,(R (R Z7566 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R Z1574 u32 32),(R Z5148 u106 106),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2417,Z5693,Z2417,Z2417⟩,⟨(R Z3099 u128 128),Z6623,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z879,(R Z4524 u109 109),Z879,Z879⟩,⟨(R u68 Z1863 68),(R Z5288 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,(R Z5785 u106 106),Z2661,Z2661⟩,⟨Z3495,(R (R Z6873 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,Z7098,(R u68 Z163 68)⟩,⟨Z1151,(R (R Z4913 u79 79) u109 109),Z1151,Z1151⟩,⟨Z2079,(R Z5449 u91 91),Z2079,Z2079⟩,⟨Z2806,(R (R Z6028 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4118 u79 79),(R (R Z7306 u64 64) u128 128),Z387⟩,⟨Z1364,(R Z5028 u79 79),Z1364,Z1364⟩,⟨Z2278,(R Z5562 u109 109),Z2278,Z2278⟩,⟨Z2946,Z6338,Z2946,Z2946⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4342 u91 91),Z7641,(R (R Z651 u79 79) u109 109)⟩,⟨Z1659,(R Z5170 u109 109),Z1659,Z1659⟩,⟨Z2454,Z5719,Z2454,Z2454⟩,⟨(R u94 Z3202 94),(R (R Z6685 u64 64) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z940,(R Z4574 u106 106),Z940,Z940⟩,⟨(R u46 Z1935 46),(R Z5320 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2697,Z5803,Z2697,Z2697⟩,⟨Z3550,Z6911,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z6953,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,(R (R Z5374 u106 106) u109 109),Z1995,Z1995⟩,⟨(R u53 Z2726 53),(R Z5829 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,Z7176,(R u65 Z213 65)⟩,⟨Z1192,(R Z4948 u79 79),Z1192,Z1192⟩,⟨Z2190,(R (R Z5482 u91 91) u109 109),Z2190,Z2190⟩,⟨(R u117 Z2848 117),Z6146,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4198,(R (R Z7443 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,(R Z5056 u79 79),Z1473,Z1473⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5661,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u57 Z3001 57),Z6440,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z715,(R Z4390 u109 109),(R (R Z7796 u64 64) u128 128),Z715⟩,⟨Z1788,(R Z5218 u91 91),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5757 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R (R Z7008 u64 64) u128 128),Z35⟩,⟨(R u117 Z1065 117),Z4668,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2025,(R Z5395 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2747 117),Z5856,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,Z3880,Z7203,Z317⟩,⟨Z1235,(R Z4976 u79 79),Z1235,Z1235⟩,⟨Z2221,(R Z5508 u91 91),Z2221,Z2221⟩,⟨(R Z2910 u128 128),Z6224,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4252,Z7499,(R u4 Z554 4)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5103,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2405,Z5679,Z2405,Z2405⟩,⟨Z3072,(R (R Z6530 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z765,Z4486,Z765,Z765⟩,⟨(R u4 Z1834 4),Z5257,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z5773 u106 106),Z2609,Z2609⟩,⟨Z3420,Z6809,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,Z7060,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1119 94),Z4708,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2064,(R (R Z5421 u91 91) u106 106),Z2064,Z2064⟩,⟨(R u53 Z2763 53),Z5962,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4074 u79 79),(R (R Z7277 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1328,(R (R (R Z5013 u79 79) u106 106) u109 109),Z1328,Z1328⟩,⟨Z2242,(R Z5545 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6282,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4306,(R (R Z7577 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1594,(R Z5153 u106 106),Z1594,Z1594⟩,⟨Z2421,Z5698,Z2421,Z2421⟩,⟨(R Z3103 u128 128),Z6634,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z899,Z4532,Z899,Z899⟩,⟨(R u53 Z1879 53),Z5296,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,(R Z5789 u109 109),Z2666,Z2666⟩,⟨Z3527,Z6884,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,(R (R Z7127 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1158,(R Z4921 u79 79),Z1158,Z1158⟩,⟨Z2083,(R (R Z5454 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u53 Z2810 53),Z6040,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,Z7367,(R u65 Z418 65)⟩,⟨Z1398,(R (R Z5032 u79 79) u109 109),Z1398,Z1398⟩,⟨(R Z2290 u106 106),Z5570,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2950 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4350 u91 91),(R (R Z7672 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R u65 Z1694 65),Z5176,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z5726 u109 109),Z2459,Z2459⟩,⟨(R Z3233 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4583 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z5328,Z1954,Z1954⟩,⟨Z2701,Z5809,Z2701,Z2701⟩,⟨Z3568,Z6917,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6969,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z4634 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2002,(R Z5378 u106 106),Z2002,Z2002⟩,⟨(R u53 Z2732 53),(R Z5834 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3859,Z7185,Z228⟩,⟨Z1209,(R (R Z4957 u79 79) u91 91),Z1209,Z1209⟩,⟨Z2198,(R (R Z5486 u91 91) u109 109),Z2198,Z2198⟩,⟨(R Z2881 u64 64),(R (R Z6166 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z514,Z4218,Z7459,Z514⟩,⟨Z1485,Z5072,Z1485,Z1485⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5665 u106 106),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z3011 57),Z6470,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z719,Z4402,Z7810,Z719⟩,⟨Z1808,(R Z5225 u106 106),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5761 u106 106) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z6764,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z4678,Z1076,Z1076⟩,⟨Z2029,Z5402,Z2029,Z2029⟩,⟨(R u117 Z2751 117),Z5860,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,Z3884,Z7229,Z330⟩,⟨(R u121 Z1268 121),(R (R Z4994 u79 79) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R Z5524 u109 109),Z2228,Z2228⟩,⟨(R u57 Z2918 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4270,(R (R Z7511 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1566,Z5113,Z1566,Z1566⟩,⟨Z2409,(R Z5684 u109 109),Z2409,Z2409⟩,⟨Z3076,Z6582,Z3076,Z3076⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4502,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),(R Z5270 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R Z5777 u106 106),Z2623,Z2623⟩,⟨Z3427,Z6827,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3757,Z7073,(R u4 Z152 4)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z2068,(R Z5429 u91 91),Z2068,Z2068⟩,⟨(R u117 Z2783 117),Z5978,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4092 u79 79) u109 109),(R (R Z7291 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1334,(R (R Z5020 u79 79) u106 106),Z1334,Z1334⟩,⟨Z2256,(R Z5549 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2938 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4326 u91 91),Z7586,(R u14 Z603 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5158,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2435,Z5705,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6652 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z913,Z4546,Z913,Z913⟩,⟨(R u117 Z1907 117),Z5308,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,(R Z5794 u109 109),Z2671,Z2671⟩,⟨Z3534,Z6899,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R (R Z7144 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1167,(R (R Z4927 u79 79) u106 106),Z1167,Z1167⟩,⟨(R u121 Z2123 121),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),Z6077,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4154,(R (R Z7387 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),(R Z5036 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2294 u106 106),Z5579,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2954 57),Z6374,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4361 u91 91),(R (R Z7687 u64 64) u128 128),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1729,Z5189,Z1729,Z1729⟩,⟨(R u46 Z2469 46),(R Z5730 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3254,Z6716,Z3254,Z3254⟩⟩,⟨⟨(R Z969 u91 91),Z4594,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,Z5336,Z1969,Z1969⟩,⟨Z2706,Z5816,Z2706,Z2706⟩,⟨Z3577,(R (R Z6931 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z6943,(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4604,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1975 u110 110),Z5360,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2715,(R Z5822 u109 109),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z176 1),Z3828,Z7156,(R u1 Z176 1)⟩,⟨Z1178,(R Z4933 u79 79),Z1178,Z1178⟩,⟨Z2140,(R (R Z5470 u91 91) u106 106),Z2140,Z2140⟩,⟨(R u117 Z2835 117),Z6102,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,Z4174,Z7399,Z440⟩,⟨(R u96 Z1439 96),(R Z5045 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2350 46),Z5586,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2976 121),Z6414,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z708,(R Z4366 u91 91),(R (R Z7731 u64 64) u128 128),Z708⟩,⟨Z1761,Z5201,Z1761,Z1761⟩,⟨Z2498,Z5748,Z2498,Z2498⟩,⟨(R Z3260 u128 128),Z6736,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z6983,(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4650,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2011,Z5383,Z2011,Z2011⟩,⟨(R u117 Z2739 117),Z5841,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3868,Z7193,(R Z276 u78 78)⟩,⟨Z1218,(R (R Z4963 u79 79) u91 91),Z1218,Z1218⟩,⟨Z2212,(R Z5498 u91 91),Z2212,Z2212⟩,⟨Z2898,Z6176,Z2898,Z2898⟩⟩,⟨⟨(R Z541 u79 79),Z4232,(R (R Z7482 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u94 Z1531 94),(R Z5088 u91 91),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5670 u106 106),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u121 Z3026 121),Z6498,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z724,Z4418,(R (R Z7826 u64 64) u128 128),Z724⟩,⟨Z1817,Z5234,Z1817,Z1817⟩,⟨Z2585,(R (R Z5766 u106 106) u109 109),Z2585,Z2585⟩,⟨Z3385,Z6779,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,Z7038,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨Z2044,Z5408,Z2044,Z2044⟩,⟨(R u53 Z2756 53),Z5866,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3967,Z7260,(R u4 Z339 4)⟩,⟨Z1302,(R (R Z5002 u79 79) u106 106),Z1302,Z1302⟩,⟨Z2235,Z5531,Z2235,Z2235⟩,⟨(R u57 Z2927 57),Z6246,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R (R Z7545 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1571,Z5137,Z1571,Z1571⟩,⟨Z2414,Z5689,Z2414,Z2414⟩,⟨Z3093,(R (R Z6598 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z851 65),(R Z4516 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z5277 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R Z5782 u106 106),Z2658,Z2658⟩,⟨Z3467,Z6861,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,Z7090,(R u68 Z159 68)⟩,⟨Z1137,(R Z4909 u79 79),Z1137,Z1137⟩,⟨Z2076,(R (R Z5446 u91 91) u109 109),Z2076,Z2076⟩,⟨(R u117 Z2788 117),Z6018,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4110 u79 79),Z7296,(R u68 Z377 68)⟩,⟨Z1352,(R Z5025 u79 79),Z1352,Z1352⟩,⟨Z2274,(R Z5559 u109 109),Z2274,Z2274⟩,⟨(R u121 Z2943 121),Z6322,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4338 u91 91) u109 109),Z7610,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5166 u109 109),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5715 u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z924,(R Z4566 u106 106),Z924,Z924⟩,⟨(R u46 Z1929 46),(R Z5315 u91 91),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2694,Z5800,Z2694,Z2694⟩,⟨Z3542,Z6905,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z6948,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4613,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z5366,Z1984,Z1984⟩,⟨(R u53 Z2721 53),(R Z5826 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,(R (R Z7171 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1182,(R Z4943 u79 79),Z1182,Z1182⟩,⟨Z2151,(R Z5474 u91 91),Z2151,Z2151⟩,⟨(R u117 Z2845 117),Z6118,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z469,Z4190,Z7425,Z469⟩,⟨(R Z1470 u30 30),(R Z5052 u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u46 Z2354 46),Z5657,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z2998 u106 106),Z6425,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z712,Z4378,Z7788,Z712⟩,⟨Z1765,(R (R Z5212 u91 91) u106 106),Z1765,Z1765⟩,⟨(R Z2505 u128 128),(R Z5754 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3335,Z6748,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z7003,(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z4658,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2021,(R Z5391 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2743 117),Z5848,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z301,Z3876,Z7200,Z301⟩,⟨(R u96 Z1226 96),(R (R Z4971 u79 79) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2217,(R Z5505 u91 91),Z2217,Z2217⟩,⟨(R Z2907 u128 128),Z6206,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z546,Z4246,Z7492,Z546⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5095 u91 91),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2402,Z5676,Z2402,Z2402⟩,⟨(R u121 Z3037 121),Z6522,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z731,(R Z4475 u106 106),(R (R Z7841 u64 64) u128 128),Z731⟩,⟨(R u4 Z1827 4),Z5251,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2606,(R Z5770 u106 106),Z2606,Z2606⟩,⟨Z3413,Z6793,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z2058,Z5414,Z2058,Z2058⟩,⟨(R u53 Z2760 53),Z5871,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4062 u79 79) u91 91),Z7265,(R u4 Z346 4)⟩,⟨(R u94 Z1315 94),(R Z5010 u79 79),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2239,(R Z5542 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6266,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,Z7567,(R u68 Z586 68)⟩,⟨(R u96 Z1581 96),(R (R Z5149 u106 106) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,Z5694,Z2418,Z2418⟩,⟨(R Z3100 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z882,Z4525,Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z5290 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,(R Z5786 u106 106),Z2662,Z2662⟩,⟨Z3501,(R (R Z6877 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,Z7099,(R u68 Z164 68)⟩,⟨Z1153,(R Z4915 u79 79),Z1153,Z1153⟩,⟨Z2080,(R Z5450 u91 91),Z2080,Z2080⟩,⟨(R u53 Z2807 53),Z6034,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R (R Z7319 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1365,(R (R Z5029 u79 79) u109 109),Z1365,Z1365⟩,⟨Z2285,(R Z5563 u109 109),Z2285,Z2285⟩,⟨(R u57 Z2947 57),Z6340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4343 u91 91),(R (R Z7642 u64 64) u128 128),(R u14 Z653 14)⟩,⟨(R u1 Z1663 1),(R Z5171 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2455 46),Z5723,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z6686 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z942,(R Z4578 u106 106),Z942,Z942⟩,⟨Z1937,(R Z5323 u91 91),Z1937,Z1937⟩,⟨Z2698,Z5805,Z2698,Z2698⟩,⟨Z3563,Z6914,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z6957,(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4626 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,(R Z5375 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2728 53),(R Z5830 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,Z7179,(R u65 Z214 65)⟩,⟨Z1198,(R Z4951 u79 79),Z1198,Z1198⟩,⟨Z2193,(R (R Z5483 u91 91) u109 109),Z2193,Z2193⟩,⟨Z2859,Z6150,Z2859,Z2859⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4206,Z7455,(R (R Z492 u78 78) u106 106)⟩,⟨(R u94 Z1476 94),Z5061,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5662,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3002 57),(R (R Z6446 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,Z4394,Z7803,Z716⟩,⟨Z1789,(R Z5220 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5758 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,Z7014,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4670,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R Z5396 u109 109),Z2026,Z2026⟩,⟨(R u117 Z2748 117),Z5857,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z323,Z3881,Z7222,Z323⟩,⟨(R u57 Z1239 57),(R Z4977 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z5521,Z2222,Z2222⟩,⟨(R Z2911 u128 128),Z6226,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4254 u91 91),(R (R Z7500 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1553,(R Z5105 u106 106),Z1553,Z1553⟩,⟨Z2406,(R Z5680 u109 109),Z2406,Z2406⟩,⟨(R Z3073 u64 64),(R (R Z6532 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),Z4490,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1836 4),(R Z5258 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R Z5774 u106 106),Z2610,Z2610⟩,⟨Z3422,Z6810,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3753,Z7065,(R u4 Z144 4)⟩,⟨(R u94 Z1120 94),Z4714,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2065,(R (R Z5423 u91 91) u109 109),Z2065,Z2065⟩,⟨(R u117 Z2780 117),Z5966,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4082 u79 79) u106 106),(R (R Z7282 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1329,(R (R Z5014 u79 79) u106 106),Z1329,Z1329⟩,⟨Z2245,(R Z5546 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2935 121),Z6284,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4310,Z7579,(R u68 Z592 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5155 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2423,Z5701,Z2423,Z2423⟩,⟨(R Z3104 u128 128),Z6642,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z903,Z4538,Z903,Z903⟩,⟨(R u53 Z1885 53),Z5297,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2667,(R Z5790 u109 109),Z2667,Z2667⟩,⟨Z3528,Z6886,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,Z7137,(R u68 Z168 68)⟩,⟨Z1161,(R (R Z4922 u79 79) u91 91),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R (R Z5456 u91 91) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z6042,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4142,Z7368,(R u65 Z421 65)⟩,⟨Z1403,(R (R Z5033 u79 79) u109 109),Z1403,Z1403⟩,⟨(R Z2291 u106 106),Z5571,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2951 57),Z6350,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4352 u91 91),(R (R Z7677 u64 64) u128 128),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u65 Z1698 65),Z5177,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z5727 u109 109),Z2461,Z2461⟩,⟨(R Z3234 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z966,(R Z4584 u106 106),Z966,Z966⟩,⟨Z1957,(R Z5330 u106 106),Z1957,Z1957⟩,⟨Z2703,Z5812,Z2703,Z2703⟩,⟨Z3570,Z6923,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z6970 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z4638 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2003,(R Z5379 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2735 53),(R Z5835 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3860,(R (R Z7187 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R u96 Z1210 96),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2199,(R (R Z5487 u91 91) u109 109),Z2199,Z2199⟩,⟨(R Z2883 u64 64),(R (R Z6168 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z515,Z4220,(R (R Z7460 u64 64) u128 128),Z515⟩,⟨Z1499,Z5076,Z1499,Z1499⟩,⟨(R u46 Z2362 46),(R Z5666 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3012 57),Z6484,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z720,Z4406,(R (R Z7811 u64 64) u128 128),Z720⟩,⟨Z1813,(R Z5227 u109 109),Z1813,Z1813⟩,⟨Z2560,(R (R Z5762 u106 106) u109 109),Z2560,Z2560⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z4682,Z1088,Z1088⟩,⟨Z2030,Z5403,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z5861,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3885,(R (R Z7237 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),(R Z4995 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5525,Z2230,Z2230⟩,⟨(R u57 Z2920 57),Z6234,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4274 u106 106),Z7513,(R u4 Z563 4)⟩,⟨Z1567,Z5114,Z1567,Z1567⟩,⟨Z2410,(R Z5685 u109 109),Z2410,Z2410⟩,⟨Z3086,Z6589,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z5271 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R Z5778 u106 106),Z2634,Z2634⟩,⟨Z3428,(R (R Z6828 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,Z7079,(R u4 Z153 4)⟩,⟨Z1130,Z4727,Z1130,Z1130⟩,⟨Z2070,(R Z5430 u91 91),Z2070,Z2070⟩,⟨(R u117 Z2784 117),Z5994,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4094 u79 79),(R (R Z7292 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1338,(R (R Z5021 u79 79) u109 109),Z1338,Z1338⟩,⟨Z2264,(R Z5550 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2939 121),Z6294,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4328 u91 91),(R (R Z7587 u64 64) u128 128),(R u14 Z609 14)⟩,⟨(R u96 Z1637 96),Z5161,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2444,Z5707,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6654,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z914,Z4548,Z914,Z914⟩,⟨(R u117 Z1909 117),Z5309,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2677,(R Z5795 u109 109),Z2677,Z2677⟩,⟨Z3536,(R (R Z6900 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3809,Z7145,(R u68 Z172 68)⟩,⟨Z1172,(R Z4928 u79 79),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R (R Z5466 u91 91) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),Z6078,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4158 u109 109),(R (R Z7391 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),(R Z5040 u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2299 46),Z5581,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2955 57),Z6390,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4362 u91 91),(R (R Z7704 u64 64) u128 128),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1734,Z5192,Z1734,Z1734⟩,⟨Z2472,(R Z5731 u109 109),Z2472,Z2472⟩,⟨Z3256,Z6717,Z3256,Z3256⟩⟩,⟨⟨Z970,Z4596,Z970,Z970⟩,⟨(R Z1971 u110 110),Z5339,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2709,(R Z5817 u109 109),Z2709,Z2709⟩,⟨Z3579,Z6932,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z6944,(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4606,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1976 u110 110),Z5362,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2716,(R Z5823 u109 109),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R (R Z7162 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1179,(R Z4934 u79 79),Z1179,Z1179⟩,⟨(R u46 Z2141 46),(R (R Z5471 u91 91) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u117 Z2836 117),Z6106,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z452 14),Z4178,Z7400,(R u14 Z452 14)⟩,⟨(R Z1444 u91 91),(R Z5046 u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u46 Z2351 46),(R Z5653 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z2977 121),Z6416,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z709,(R Z4367 u91 91),(R (R Z7775 u64 64) u128 128),Z709⟩,⟨(R Z1762 u106 106),Z5205,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5750,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z3261 u128 128),Z6739,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z6990,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4651,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2012,Z5388,Z2012,Z2012⟩,⟨(R u117 Z2740 117),Z5842,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3873,Z7196,(R Z279 u78 78)⟩,⟨Z1221,(R (R Z4964 u79 79) u91 91),Z1221,Z1221⟩,⟨Z2214,(R Z5501 u91 91),Z2214,Z2214⟩,⟨Z2901,Z6178,Z2901,Z2901⟩⟩,⟨⟨(R Z543 u91 91),Z4234,(R (R Z7487 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u94 Z1533 94),(R Z5090 u91 91),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z5671 u106 106),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 Z3027 121),Z6501,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z725,Z4470,(R (R Z7831 u64 64) u128 128),Z725⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨Z2600,(R (R Z5767 u106 106) u109 109),Z2600,Z2600⟩,⟨Z3386,Z6784,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,Z7039,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 Z1107 94),Z4692,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2052,Z5409,Z2052,Z2052⟩,⟨(R u53 Z2757 53),Z5867,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4050 u79 79),Z7262,(R u4 Z340 4)⟩,⟨(R Z1310 u30 30),(R Z5003 u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2236,(R Z5532 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z6250,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,Z7555,(R u68 Z580 68)⟩,⟨Z1572,(R Z5138 u106 106),Z1572,Z1572⟩,⟨Z2415,Z5691,Z2415,Z2415⟩,⟨Z3094,(R (R Z6600 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z859,Z4520,Z859,Z859⟩,⟨(R u68 Z1860 68),Z5278,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z5783 u106 106),Z2659,Z2659⟩,⟨Z3471,(R (R Z6862 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,Z7093,(R u68 Z161 68)⟩,⟨Z1141,(R (R Z4911 u79 79) u106 106),Z1141,Z1141⟩,⟨Z2077,(R Z5447 u91 91),Z2077,Z2077⟩,⟨(R u117 Z2789 117),Z6022,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4114 u79 79),Z7298,(R u68 Z378 68)⟩,⟨Z1358,(R Z5026 u79 79),Z1358,Z1358⟩,⟨Z2275,(R Z5560 u109 109),Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6326,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4340 u91 91) u109 109),(R (R Z7622 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1649 96),(R Z5168 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2452 u79 79),(R Z5717 u109 109),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩,⟨⟨Z935,(R Z4567 u106 106),Z935,Z935⟩,⟨Z1931,(R (R Z5317 u91 91) u106 106),Z1931,Z1931⟩,⟨Z2695,Z5801,Z2695,Z2695⟩,⟨Z3543,Z6908,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z6951,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4614,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1986,Z5367,Z1986,Z1986⟩,⟨(R u53 Z2724 53),(R Z5827 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R (R Z7172 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1186,(R (R Z4944 u79 79) u109 109),Z1186,Z1186⟩,⟨(R u46 Z2154 46),(R Z5479 u91 91),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2846 117),Z6134,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4194 u91 91),(R (R Z7433 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R Z1471 u30 30),(R Z5053 u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5658,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z2999,Z6430,Z2999,Z2999⟩⟩,⟨⟨Z713,(R Z4382 u106 106),(R (R Z7790 u64 64) u128 128),Z713⟩,⟨Z1782,(R (R Z5214 u91 91) u109 109),Z1782,Z1782⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5755 u106 106),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3337,Z6749,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,Z7006,(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4662,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2023,(R Z5393 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2744 117),Z5852,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z302,Z3877,(R (R Z7201 u64 64) u128 128),Z302⟩,⟨(R u96 Z1228 96),(R Z4972 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,(R Z5506 u91 91),Z2219,Z2219⟩,⟨Z2908,Z6214,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z548 4),Z4248,Z7494,(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5098 u91 91),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2403,Z5677,Z2403,Z2403⟩,⟨(R u121 Z3039 121),Z6524,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,Z4478,(R (R Z7847 u64 64) u128 128),Z758⟩,⟨(R u4 Z1831 4),Z5252,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,(R Z5771 u106 106),Z2607,Z2607⟩,⟨Z3415,Z6804,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,Z7056,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 Z1116 94),Z4704,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2059,Z5417,Z2059,Z2059⟩,⟨(R u53 Z2761 53),Z5954,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4064 u79 79) u91 91),(R (R Z7271 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u94 Z1319 94),(R Z5011 u79 79),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2240,(R (R Z5543 u106 106) u109 109),Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z6270,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4302,Z7569,(R u68 Z587 68)⟩,⟨(R u96 Z1583 96),(R Z5150 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2419,Z5696,Z2419,Z2419⟩,⟨(R Z3101 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z885,Z4527,Z885,Z885⟩,⟨Z1871,(R Z5291 u109 109),Z1871,Z1871⟩,⟨Z2663,(R Z5787 u106 106),Z2663,Z2663⟩,⟨Z3503,(R (R Z6882 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,Z7116,(R u68 Z165 68)⟩,⟨Z1155,(R Z4919 u79 79),Z1155,Z1155⟩,⟨Z2081,(R Z5452 u91 91),Z2081,Z2081⟩,⟨(R u53 Z2808 53),Z6036,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R (R Z7342 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1367,(R (R Z5030 u79 79) u109 109),Z1367,Z1367⟩,⟨Z2287,(R Z5564 u109 109),Z2287,Z2287⟩,⟨(R u57 Z2948 57),Z6342,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4344 u91 91),(R (R Z7659 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u65 Z1689 65),Z5172,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2456 46),Z5724,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3211,(R (R Z6688 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z950,(R Z4579 u106 106),Z950,Z950⟩,⟨(R u46 Z1939 46),(R Z5325 u91 91),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2699,Z5806,Z2699,Z2699⟩,⟨Z3564,Z6915,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z6958 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4628 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z5376 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2729 53),(R Z5832 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3854,Z7181,(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R (R Z4954 u79 79) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,(R (R Z5484 u91 91) u109 109),Z2194,Z2194⟩,⟨Z2878,Z6158,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4210,Z7456,Z493⟩,⟨(R u94 Z1479 94),(R Z5063 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u46 Z2359 46),(R Z5663 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 Z3003 57),(R (R Z6448 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z717,Z4398,Z7806,Z717⟩,⟨Z1799,(R Z5221 u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5759 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z6759,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2027,Z5397,Z2027,Z2027⟩,⟨(R u117 Z2749 117),Z5858,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,Z7225,(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R Z4978 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z5522 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2914 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4258,Z7501,(R u4 Z557 4)⟩,⟨Z1564,(R Z5107 u109 109),Z1564,Z1564⟩,⟨Z2407,(R Z5681 u109 109),Z2407,Z2407⟩,⟨(R Z3074 u64 64),Z6574,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4494,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),(R Z5268 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R Z5775 u106 106),Z2611,Z2611⟩,⟨Z3424,Z6816,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3754,(R (R Z7067 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u94 Z1122 94),Z4718,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2066,(R Z5424 u91 91),Z2066,Z2066⟩,⟨(R u117 Z2781 117),Z5970,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4084 u79 79) u106 106),Z7284,(R u68 Z361 68)⟩,⟨Z1330,(R (R Z5017 u79 79) u106 106),Z1330,Z1330⟩,⟨Z2248,(R Z5547 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2936 121),Z6286,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,(R Z4314 u91 91),Z7580,Z595⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5156 u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2432,Z5702,Z2432,Z2432⟩,⟨Z3105,Z6644,Z3105,Z3105⟩⟩,⟨⟨Z908,Z4540,Z908,Z908⟩,⟨(R u117 Z1900 117),Z5302,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,(R Z5792 u109 109),Z2668,Z2668⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,Z7140,(R u68 Z169 68)⟩,⟨Z1163,(R Z4923 u79 79),Z1163,Z1163⟩,⟨(R u57 Z2089 57),(R Z5462 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),Z6044,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4146,(R (R Z7369 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1410,(R (R Z5034 u79 79) u109 109),Z1410,Z1410⟩,⟨(R Z2292 u106 106),Z5573,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2952 57),Z6354,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4354 u91 91),(R (R Z7681 u64 64) u128 128),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u46 Z2465 46),(R Z5728 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3235 u64 64),Z6713,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4586 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R Z5332 u109 109),Z1963,Z1963⟩,⟨Z2704,Z5813,Z2704,Z2704⟩,⟨Z3574,Z6925,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z6973,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z4642 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R Z5380 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2736 53),(R Z5836 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3861,Z7188,Z251⟩,⟨Z1212,(R (R Z4959 u79 79) u91 91),Z1212,Z1212⟩,⟨Z2204,(R Z5488 u91 91),Z2204,Z2204⟩,⟨Z2892,Z6170,Z2892,Z2892⟩⟩,⟨⟨Z517,(R Z4222 u109 109),(R (R Z7473 u64 64) u128 128),Z517⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5078 u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z5667 u106 106),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 Z3013 57),(R (R Z6489 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z721,Z4410,(R (R Z7817 u64 64) u128 128),Z721⟩,⟨Z1814,Z5228,Z1814,Z1814⟩,⟨Z2576,(R (R Z5763 u106 106) u109 109),Z2576,Z2576⟩,⟨Z3373,Z6776,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z4683,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2033,Z5404,Z2033,Z2033⟩,⟨Z2753,Z5862,Z2753,Z2753⟩⟩,⟨⟨(R Z333 u79 79),Z3886,Z7243,(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R Z4996 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z5526,Z2232,Z2232⟩,⟨(R u57 Z2921 57),Z6236,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4275 u106 106),Z7520,(R u4 Z564 4)⟩,⟨Z1568,(R Z5128 u106 106),Z1568,Z1568⟩,⟨Z2411,(R Z5686 u109 109),Z2411,Z2411⟩,⟨Z3087,Z6590,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z840 65),Z4508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5273 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,(R Z5779 u106 106),Z2635,Z2635⟩,⟨Z3430,(R (R Z6838 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R (R Z7081 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1132,Z4730,Z1132,Z1132⟩,⟨Z2071,(R Z5443 u91 91),Z2071,Z2071⟩,⟨(R u117 Z2785 117),Z6002,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4098 u79 79),Z7293,(R u68 Z371 68)⟩,⟨Z1346,(R Z5022 u79 79),Z1346,Z1346⟩,⟨Z2267,(R Z5551 u109 109),Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z6298,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z615,(R (R Z4330 u91 91) u106 106),Z7597,Z615⟩,⟨(R u96 Z1640 96),Z5163,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2448 u109 109),(R Z5708 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6662,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z915,(R Z4554 u106 106),Z915,Z915⟩,⟨(R u117 Z1913 117),Z5310,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2680,Z5796,Z2680,Z2680⟩,⟨Z3538,Z6901,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,Z7147,(R u68 Z173 68)⟩,⟨Z1174,(R (R Z4929 u79 79) u109 109),Z1174,Z1174⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5467 u91 91) u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u53 Z2822 53),Z6092,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4162,(R (R Z7396 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1435,(R Z5041 u79 79),Z1435,Z1435⟩,⟨(R u46 Z2302 46),Z5582,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z2956 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4363 u91 91),(R (R Z7711 u64 64) u128 128),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1736,Z5196,Z1736,Z1736⟩,⟨Z2485,Z5732,Z2485,Z2485⟩,⟨Z3257,Z6719,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z976 4),Z4599,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1972 u110 110),(R Z5353 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2710,(R Z5819 u109 109),Z2710,Z2710⟩,⟨Z3583,Z6934,Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31018 ok31018)
