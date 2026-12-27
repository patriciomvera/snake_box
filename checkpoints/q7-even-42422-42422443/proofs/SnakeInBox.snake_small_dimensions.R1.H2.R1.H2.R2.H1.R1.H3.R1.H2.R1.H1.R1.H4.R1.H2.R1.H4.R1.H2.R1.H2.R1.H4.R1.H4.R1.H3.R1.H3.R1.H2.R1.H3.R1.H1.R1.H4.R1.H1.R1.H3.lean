import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3892674565) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 7896026214343152943150) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 8855419057754612645974) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 6789077440436839301140) (lf 2007219) (lf 2007219))) (node (node (lf 1812062219) (lf 963870384875814966) (lf 1812062219) (lf 1812062219)) (node (lf 31339772698647) (lf 139646432919604) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832845004) (lf 1022439171136667668) (lf 14832845004) (lf 14832845004)) (node (lf 2089211) (lf 8191210137324945391642) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238889312262) (lf 15436128358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5570650179) (lf 8486466144289054965814) (lf 5570650179) (lf 5570650179)) (node (lf 62129454243941) (lf 1022439173015715888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 8117360117232259432486) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 426028) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 139651667968076) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 8191093036038052151308) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 127556637229126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 139647037456428) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 1035923578652573742) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748119) (lf 1144034160576266330) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7305703368091958116372) (lf 8389566565) (lf 8389566565))) (node (node (lf 43433863553039) (lf 475141) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 16643981364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139652943790294) (lf 16845586458) (lf 139652943790294) (lf 139652943790294)) (node (lf 1148555360443547838) (lf 828759092217905184) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825475609) (lf 1035945571099918422) (lf 3825475609) (lf 3825475609)) (node (lf 1026930679425286276) (lf 9372062982216054931510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 16845881406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 104465416306736) (lf 3424565) (lf 3424565))) (node (node (lf 125355399856260) (lf 136347495383084) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 981902372551442510) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 114358605185036) (lf 7449927759) (lf 7449927759)) (lf 3506539))) (node (node (node (lf 122887) (lf 1080959577141149742) (lf 122887) (lf 122887)) (node (lf 62125695688745) (lf 963865986091106350) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401625) (lf 1022399588180606988) (lf 5973401625) (lf 5973401625)) (node (lf 16712130791) (lf 122055723565076) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 136347764326452) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 124809468690464) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 1044942872669356064) (lf 3326217) (lf 3326217))) (node (node (lf 1794203) (lf 1035953267681312868) (lf 1794203) (lf 1794203)) (node (lf 1035945575395639430) (lf 16107044922) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579047833768) (lf 14496325720) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447494) (lf 16107044908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 52232104534087) (lf 1144046255204073550) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577312605488510795824) (lf 9529720846) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408249))) (node (node (node (lf 1384583) (lf 125351036878855) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1116988373421981742) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 16845471756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 8117396137233185439766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 136348502523982) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 963870381587415094) (lf 1564855) (lf 1564855)) (node (lf 9003056068993060733092) (lf 15235055652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326229) (lf 91270471270436) (lf 3326229) (lf 3326229))) (node (node (lf 12819062935) (lf 136348368339064) (lf 12819062935) (lf 12819062935)) (node (lf 14027399365) (lf 1144046255204073530) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 6493920523659648335884) (lf 1941707) (lf 1941707)) (node (lf 3244369) (lf 8560181070686570725444) (lf 3244369) (lf 3244369))) (node (node (lf 15637749927) (lf 1144040757645852716) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 126459138850916) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 8560117990604973473806) (lf 974965) (lf 974965)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 1105964) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 11677417518) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981902380672499858) (lf 9371972927815693402198) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 84672327663636) (lf 2023603) (lf 2023603))) (node (node (lf 10403045515) (lf 1035927978779656246) (lf 10403045515) (lf 10403045515)) (node (lf 93696104703966975552176150) (lf 112158508154932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523604059) (lf 16845537300) (lf 8523604059) (lf 8523604059)) (node (lf 1711436586065756268) (lf 118757591285786) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429642899) (lf 16107233392) (lf 14429642899) (lf 14429642899)) (node (lf 13624729795) (lf 9371909859828724056118) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 16845766704) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 8117423167627042734118) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 139646432870444) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688525) (lf 1026932873548824652) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 8191147079233580695564) (lf 8389501005) (lf 8389501005)) (node (lf 3457381) (lf 118761215164496) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 95666437570606) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 1144009971320078382) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 1080989263216902244) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 96766955749396) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 119855827861562) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 117656066375732) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376071249) (lf 124806381305888) (lf 6376071249) (lf 6376071249)) (node (lf 3195139) (lf 999895880608120864) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1026940570734198874) (lf 12416393367) (lf 12416393367)) (node (lf 56630151028807) (lf 1144026463994478650) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 108863462883376) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 1080976068271767596) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 117656066375758) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 122055186694156) (lf 7449731119) (lf 7449731119)) (lf 3408241))) (node (node (node (lf 1171591) (lf 95666572329006) (lf 1171591) (lf 1171591)) (node (lf 11216124826914795094032) (lf 9371927869829187059758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043081) (lf 1022408384273760268) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 792716001010778134) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456909) (lf 1035940073407561804) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 100060793094198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892579) (lf 1859616) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 972891874627551264) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 1144039658604183652) (lf 10403094669) (lf 10403094669)) (node (lf 5973286983) (lf 1080981565829988410) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 1044959922884509788) (lf 1007725) (lf 1007725)) (node (lf 3260741) (lf 122058139484216) (lf 3260741) (lf 3260741))) (node (node (lf 3288670247) (lf 1035945568885194796) (lf 3288670247) (lf 3288670247)) (node (lf 100949364581849158054887438) (lf 119861129461846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074417) (lf 90169483231246) (lf 132507192074417) (lf 132507192074417)) (lf 3506553))) (node (node (node (lf 1384581) (lf 9060712500) (lf 1384581) (lf 1384581)) (node (lf 100067571941522) (lf 100060793061428) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610379350171) (lf 936826794463068174) (lf 122610379350171) (lf 122610379350171)) (node (lf 136904835801273) (lf 107762206408726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 9060712526) (lf 14161207443) (lf 14161207443)) (node (lf 2089151) (lf 1080963973643878454) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798918) (lf 936839988602601510) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277079) (lf 101166076067876) (lf 3277079) (lf 3277079))) (node (node (lf 14966841499) (lf 139646433460231) (lf 14966841499) (lf 14966841499)) (node (lf 15638077641) (lf 13690847308) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 81373255860236) (lf 1958091) (lf 1958091)) (node (lf 3490135) (lf 8191345268403510935620) (lf 3490135) (lf 3490135))) (node (node (lf 12416589993) (lf 139646433460268) (lf 12416589993) (lf 12416589993)) (node (lf 132505178579145) (lf 139653278580836) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007735) (lf 104463134605326) (lf 1007735) (lf 1007735)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 126452763508780) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 918829986730311726) (lf 26941189349391) (lf 26941189349391)) (node (lf 47834326425623) (lf 8486529214475047567450) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 972858889278324756) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 100063880069127) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107859607) (lf 131948912164916) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 1022413882503069718) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 855774093314916384) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1015813) (lf 1253401) (lf 1253401)) (node (lf 11953832472922519257092) (lf 981884782647132214) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 1022439173552586808) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 8191291208715307974694) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 1080963973643681836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 14362001486) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 101164465455116) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 127557308317776) (lf 3424615) (lf 3424615)))) (node (node (node (lf 172037) (lf 95666571952174) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 126455514972206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 1080990362728530022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 8191183112428646236180) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731791) (lf 131950455947322) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 119855089664052) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241853473) (lf 124807723647008) (lf 6241853473) (lf 6241853473)) (node (lf 3482023) (lf 972878680487821344) (lf 3482023) (lf 3482023))) (node (node (lf 14564139161) (lf 1117012563415990362) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 125351037091898) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 972891875365814352) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309881) (lf 8191345257408394657840) (lf 3309881) (lf 3309881))) (node (node (lf 127005338443943) (lf 131948912164908) (lf 127005338443943) (lf 127005338443943)) (node (lf 8117504253868195217548) (lf 119855089664078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 81373390077966) (lf 17114718439) (lf 17114718439)) (lf 3506545))) (node (node (node (lf 139271) (lf 3892740101) (lf 139271) (lf 139271)) (node (lf 11879702673) (lf 1026916380874407982) (lf 11879702673) (lf 11879702673)) (node (lf 136354006220952) (lf 1022425976460066828) (lf 136354006220952) (lf 136354006220952)) (node (lf 16577650871) (lf 990874387567869974) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1089614) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1116992771199549494) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 990910671452045344) (lf 3244303) (lf 3244303))) (node (node (lf 14832328845) (lf 1117019160351539302) (lf 14832328845) (lf 14832328845)) (node (lf 7047028805) (lf 1080983764853276730) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 15571116136) (lf 909355) (lf 909355)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975))) (node (node (lf 3825541157) (lf 1117012562409111596) (lf 3825541157) (lf 3825541157)) (node (lf 44535523156041) (lf 14362312790) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057660081) (lf 8560036925811680657422) (lf 132507057660081) (lf 132507057660081)) (lf 3391869))) (node (node (node (lf 1646737) (lf 100064484081718) (lf 1646737) (lf 1646737)) (node (lf 11363716797751741530132) (lf 100063880069172) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224362949183415074970) (lf 16845488142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9187586568371679461560) (lf 120956346138646) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1243006692703223812) (lf 14362001415) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 16845684774) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244315) (lf 108862657576996) (lf 3244315) (lf 3244315))) (node (node (lf 14966841487) (lf 95662746484780) (lf 14966841487) (lf 14966841487)) (node (lf 6107537483) (lf 1144026463994495052) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 7674539165976971395084) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 8117504250012521594950) (lf 3440987) (lf 3440987))) (node (node (lf 3154485291) (lf 963865983540690990) (lf 3154485291) (lf 3154485291)) (node (lf 1080978823225868432) (lf 139653412798566) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 811091) (lf 8117504219226196017166) (lf 811091) (lf 811091)) (lf 136348502523909)))) (node (node (node (node (lf 1204359) (lf 136348368306220) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 11677581358) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511405016791359471638) (lf 9371981937213971415130) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 13758472331) (lf 5234966533) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 14630469684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612375) (lf 15234940950) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544365527102) (lf 891803990382395424) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893719) (lf 17046741118) (lf 5972893719) (lf 5972893719)) (node (lf 125907840311491) (lf 1035927978175676470) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205487591464) (lf 1022425979815510078) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 122056931524646) (lf 3211569) (lf 3211569))) (node (node (lf 88253503491431971867082756) (lf 475180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114947084) (lf 16107044942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 107761535320076) (lf 8523751535) (lf 8523751535)) (node (lf 3309929) (lf 8560289170271767347292) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1220741) (lf 1026916381478387758) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 139649654702126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1144046255204171888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 108861583835156) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 9060712506) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 126452159529012) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585318752055656480) (lf 114355853721632) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3211529) (lf 972881979022753824) (lf 3211529) (lf 3211529))) (node (node (lf 1270046982567772170) (lf 1144034161046044762) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 963880284776317062) (lf 14362001466) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 15235416144) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473723) (lf 8117423177522647384120) (lf 3473723) (lf 3473723))) (node (node (lf 127005875364007) (lf 14362001452) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 1117019159478976590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385)) (lf 3473779))) (node (node (node (lf 79791760605869320014184452) (lf 1089588) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 1035923580129165358) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1022439170599796748) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 91269531746326) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422740499) (lf 126452763508814) (lf 3422740499) (lf 3422740499)) (node (lf 69823216672815) (lf 9150503894947532996662) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 936838889090973732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 14764703776) (lf 3195157) (lf 3195157))) (node (node (lf 1810581) (lf 1144040758115811430) (lf 1810581) (lf 1810581)) (node (lf 13490512069) (lf 1080989262411497530) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 78074720927756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408207) (lf 120959030493246) (lf 3408207) (lf 3408207))) (node (node (lf 7046897705) (lf 1144039658134208556) (lf 7046897705) (lf 7046897705)) (node (lf 7583965263) (lf 131956025983066) (lf 7583965263) (lf 7583965263)) (node (lf 8892402629997261095088) (lf 7674638246268285353998) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3506557))) (node (node (node (lf 7379454317793767374980) (lf 100060793061383) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772796951) (lf 119852807700532) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369947) (lf 1022408384810631188) (lf 8389369947) (lf 8389369947)) (node (lf 1024123) (lf 10335027226) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 131953610063926) (lf 1515697) (lf 1515697)) (node (lf 8781695141208057757862) (lf 1022431476434206768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244321) (lf 8191345250811324891172) (lf 3244321) (lf 3244321))) (node (node (lf 122058542629006) (lf 1080959575597105196) (lf 122058542629006) (lf 122058542629006)) (node (lf 13758980291) (lf 126457528238156) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 990868890009731084) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 118760544075846) (lf 3318163) (lf 3318163))) (node (node (lf 11745452195) (lf 95665833541678) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 16644014200) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 120955809267726) (lf 2023669) (lf 2023669)) (lf 95666571690028))))) (node (node (node (node (node (lf 548871) (lf 8925954092) (lf 548871) (lf 548871)) (node (lf 11068262641749675245580) (lf 8486322024702932336686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134419) (lf 981902374833176662) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 7969669061156398088212) (lf 2056439) (lf 2056439))) (node (node (lf 2885804043) (lf 981884783251111990) (lf 2885804043) (lf 2885804043)) (node (lf 34638307581975) (lf 112155421147188) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 104463939911706) (lf 2056411) (lf 2056411))) (node (node (lf 12282175639) (lf 15436144742) (lf 12282175639) (lf 12282175639)) (node (lf 13356277955) (lf 8855401025763917086774) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 96768163708966) (lf 3227943) (lf 3227943))) (node (node (lf 87650737709102135901454371) (lf 119852807651372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1679437) (lf 8486466156383682871372) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 7674593209172499939340) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 8117540284307098763344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 95666437521454) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 1080959575597367342) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881991) (lf 8855473108646722584676) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 7674638249566820237332) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961448974183116652550) (lf 1089594) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653868811560468630) (lf 1015860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376104025) (lf 124805575901216) (lf 6376104025) (lf 6376104025)) (node (lf 1148555359906676926) (lf 882802288551657504) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5972959257) (lf 1080981567373705302) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878649892996) (lf 1144014369366966326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 1022438074846249028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473717) (lf 7674728336952530599984) (lf 3473717) (lf 3473717))) (node (node (lf 125355601207428) (lf 8321974316) (lf 125355601207428) (lf 125355601207428)) (node (lf 121510062301381) (lf 1026938369496236110) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 118756651761676) (lf 7449927727) (lf 7449927727)) (lf 3539307))) (node (node (node (lf 188423) (lf 1116988374025961518) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 8486484154289517969454) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901705) (lf 1022401787203895308) (lf 8120901705) (lf 8120901705)) (node (lf 16712130775) (lf 127553281785876) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 13690830855) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 1144050653250650164) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 138003608223776) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 13153894432) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 1117018060839911524) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 16643981370) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 15235481688) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 118759604551736) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 16643981356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 136347764326478) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488242360368) (lf 6125057700878335901710) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3424633))) (node (node (node (lf 1646727) (lf 126452763508788) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 9372062977818008420398) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825607806998102042) (lf 137998239006734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641238745) (lf 101165136543766) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161191059) (lf 8322138117) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 981884780365332534) (lf 17114325175) (lf 17114325175)) (node (lf 9003074083391570215076) (lf 16845668388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162391) (lf 7674638258362913259556) (lf 3162391) (lf 3162391))) (node (node (lf 14966546583) (lf 136348502556792) (lf 14966546583) (lf 14966546583)) (node (lf 14564270277) (lf 136347764326458) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675)) (node (lf 3408215) (lf 108864805060676) (lf 3408215) (lf 3408215))) (node (node (lf 11879653541) (lf 131949717749804) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 131956697071716) (lf 7583965257) (lf 7583965257)) (node (lf 958563) (lf 101164599672846) (lf 958563) (lf 958563)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 119855693643820) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 1116988373153038382) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1761367) (lf 1035945570361720918) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 792714901499150356) (lf 2056419) (lf 2056419))) (node (node (lf 11476787339) (lf 1035927978913873974) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730988573316399126) (lf 639028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054863) (lf 1022401787874983958) (lf 6376054863) (lf 6376054863)) (node (lf 1711436586065756252) (lf 120956614574106) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 118209782145171) (lf 16644087928) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1022421581366280248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391789) (lf 104464745218086) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 100059450884140) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 9371972922318135263308) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 96766418878476) (lf 8389500973) (lf 8389500973)) (node (lf 3539301) (lf 8191345275000580702288) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 95666571788334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 9372026978707803340900) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 7674674278363839266836) (lf 8523817079) (lf 8523817079))) (node (node (lf 783705509597364358) (lf 125353251864634) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524279136309) (lf 1144031961552699444) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376071201) (lf 138000520839200) (lf 6376071201) (lf 6376071201)) (node (lf 3260675) (lf 1044931877552914464) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 1026940570868416602) (lf 14563877015) (lf 14563877015)) (node (lf 56630687948871) (lf 639034) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 1044959921408114758) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473719) (lf 8117504237917893689392) (lf 3473719) (lf 3473719))) (node (node (lf 88858040197222780681601030) (lf 112158508154924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1144031961552699470) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 127552744914956) (lf 16175194343) (lf 16175194343)) (lf 3441009))) (node (node (node (lf 1237127) (lf 1144009971790233646) (lf 1237127) (lf 1237127)) (node (lf 11216124826914660876304) (lf 8486529190285791756334) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136903762043033) (lf 1022413881831981068) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783927) (lf 828744798566613014) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940557) (lf 112159112527948) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957843482) (lf 12214288438) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859779) (lf 2056224) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 990906273405468704) (lf 3326221) (lf 3326221))) (node (node (lf 1269909) (lf 1144039658738401380) (lf 1269909) (lf 1269909)) (node (lf 7047028807) (lf 1117010363385823290) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 15235514460) (lf 893003) (lf 893003)) (node (lf 3293509) (lf 127555697705016) (lf 3293509) (lf 3293509))) (node (node (lf 3825541159) (lf 117656066375724) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 126458199326806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 7305658328797149446158) (lf 132507191877809) (lf 132507191877809)) (lf 3187075))) (node (node (node (lf 1646725) (lf 139646432870405) (lf 1646725) (lf 1646725)) (node (lf 31339638464533) (lf 12214255668) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 1022431474152505358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933528) (lf 108861718052886) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013756563) (lf 139647037456462) (lf 12013756563) (lf 12013756563)) (node (lf 12819292335) (lf 1116992771199713334) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798886) (lf 1022438072832983078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293463) (lf 104464611000356) (lf 3293463) (lf 3293463))) (node (node (lf 12819030159) (lf 139647037456508) (lf 12819030159) (lf 12819030159)) (node (lf 15638143177) (lf 963882476215320652) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 6493929530858903093260) (lf 1958059) (lf 1958059)) (node (lf 3227993) (lf 120959433146436) (lf 3227993) (lf 3227993))) (node (node (lf 15637815465) (lf 819750793317351470) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579089) (lf 131956831289446) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 107761669537806) (lf 974947) (lf 974947)) (lf 100064484048903)))) (node (node (node (node (lf 1335429) (lf 131948911886341) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 112161863598126) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232641372183) (lf 8855464095949909688410) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 990873288056242196) (lf 1859763) (lf 1859763))) (node (node (lf 9887797105876965343236) (lf 100064618840118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 8322138164) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 11006148640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910037) (lf 1089660) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 9371927874227233570870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1044959920468590648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408175) (lf 114360350015526) (lf 3408175) (lf 3408175))) (node (node (lf 1351717) (lf 1116992771199516716) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 14630469710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 7674701295563557027852) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 8191345279398627213400) (lf 3457383) (lf 3457383)))) (node (node (node (lf 303109) (lf 11678031918) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 131953073193006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 9372026979807314968678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 101165002326036) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 136348368306234) (lf 3288473615) (lf 3288473615)) (node (lf 66524279119897) (lf 1144034160575987764) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241787937) (lf 138001863180320) (lf 6241787937) (lf 6241787937)) (node (lf 3514795) (lf 1044936275599491104) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667668) (lf 119855693922394) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 98531217821735768226848774) (lf 131948912164922) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 1022435876628267088) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 120958090969136) (lf 3359035) (lf 3359035))) (node (node (lf 127005875314855) (lf 136347495546924) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707800064226900869260) (lf 1144034160575987790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 675618011578810382) (lf 16040911023) (lf 16040911023)) (lf 3359091))) (node (node (node (lf 204817) (lf 8925954100) (lf 204817) (lf 204817)) (node (lf 16174686383) (lf 9371972905825460846638) (lf 16174686383) (lf 16174686383)) (node (lf 1117012018962432152) (lf 1022431474018287628) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2039929) (lf 10066591766) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1105998) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 100063880101942) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1022421580024102948) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 999917870841004064) (lf 3260687) (lf 3260687))) (node (node (lf 1810587) (lf 1117019160485757030) (lf 1810587) (lf 1810587)) (node (lf 5973352521) (lf 1117012562409111610) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 639588115048153100) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 114361960628286) (lf 3260743) (lf 3260743))) (node (node (lf 7046766629) (lf 119855089664044) (lf 7046766629) (lf 7046766629)) (node (lf 5436465229) (lf 139652339056726) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 91268994875406) (lf 132506789224625) (lf 132506789224625)) (lf 3416479))) (node (node (node (lf 1384601) (lf 100064618299446) (lf 1384601) (lf 1384601)) (node (lf 93091568007182266614972436) (lf 1144014369366392884) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956382669815962) (lf 124804502126612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531562716496056) (lf 127553416003606) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10182836929063844724740) (lf 14362402902) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564857) (lf 119858981978166) (lf 1564857) (lf 1564857)) (node (lf 135805189808295) (lf 1022418282294476848) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277083) (lf 7969930278730879074340) (lf 3277083) (lf 3277083))) (node (node (lf 104463940632718) (lf 11677319212) (lf 104463940632718) (lf 104463940632718)) (node (lf 6107553867) (lf 117661435084876) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 84671790792716) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 8560226107782356140102) (lf 3473755) (lf 3473755))) (node (node (lf 3959791659) (lf 981880382318608430) (lf 3959791659) (lf 3959791659)) (node (lf 131955422757008) (lf 136355548954736) (lf 131955422757008) (lf 131955422757008)) (node (lf 811059) (lf 114358739402766) (lf 811059) (lf 811059)) (lf 136348368306183)))) (node (node (node (node (lf 1335431) (lf 8926494764) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 963865983540903982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 1080983765658763354) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 8117306064141126238228) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758505101) (lf 8926117946) (lf 13758505101) (lf 13758505101)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070935) (lf 16845553686) (lf 14967070935) (lf 14967070935)) (node (lf 115457101795695841518534718) (lf 936839987327189024) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214797333) (lf 17046683655) (lf 2214797333) (lf 2214797333)) (node (lf 125907840344261) (lf 9371981917422762115126) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205353373736) (lf 936853182742134846) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260721) (lf 127554489745446) (lf 3260721) (lf 3260721))) (node (node (lf 88255274378863047984037892) (lf 117653516009516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939107644646129676) (lf 16643981390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023)) (node (lf 3359083) (lf 122060555403356) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1351813) (lf 1035923580733145134) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 8043744282121173909550) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1144050653250683000) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 114359142055956) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 139646903238714) (lf 5435957261) (lf 5435957261)) (node (lf 12416639145) (lf 1144040757645852724) (lf 12416639145) (lf 12416639145)) (node (lf 1585318752055590944) (lf 124808529051680) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3227913) (lf 999903577189629984) (lf 3227913) (lf 3227913))) (node (node (lf 1270064574753816586) (lf 1144034160575987719) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1035937878814244998) (lf 14630469690) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063144) (lf 16846028880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 104465953177656) (lf 3522875) (lf 3522875))) (node (node (lf 6715398561535624495238) (lf 14630469676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 52232238784583) (lf 126452159529038) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 792711602964267022) (lf 62129454063665) (lf 62129454063665)) (lf 3506547))) (node (node (node (lf 1106053) (lf 425991) (lf 1106053) (lf 1106053)) (node (lf 1080961229026295952) (lf 9371981913024715604014) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133398278171) (lf 1130525561656688652) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466033208) (lf 8117360108436166410262) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5570224147) (lf 126452897726542) (lf 5570224147) (lf 5570224147)) (node (lf 1432213954964701230) (lf 918834387863830582) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9003074085041039229124) (lf 1022438072698765348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227925) (lf 14898937888) (lf 3227925) (lf 3227925))) (node (node (lf 1810573) (lf 131950321827952) (lf 1810573) (lf 1810573)) (node (lf 14027399367) (lf 125352647884858) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 5682263784414951669772) (lf 1958125) (lf 1958125)) (node (lf 3440975) (lf 122058542137406) (lf 3440975) (lf 3440975))) (node (node (lf 11342766245) (lf 1080990361923141676) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 136354072559706) (lf 5436465169) (lf 5436465169)) (node (lf 1085498367919390896) (lf 8117360104038119899150) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539325))) (node (node (node (lf 1138699) (lf 100064618463286) (lf 1138699) (lf 1138699)) (node (lf 34638441930791) (lf 125351036928052) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725718605901) (lf 1022425976996937748) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040507) (lf 91269800181786) (lf 1040507) (lf 1040507))) (node (node (lf 10256632912558071889926) (lf 15301640199) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12752191664) (lf 136351656640566) (lf 12752191664) (lf 12752191664)) (node (lf 9076843046387410583718) (lf 936845487771353136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 120957285662756) (lf 3277089) (lf 3277089))) (node (node (lf 122058542596238) (lf 1116988373152940076) (lf 122058542596238) (lf 122058542596238)) (node (lf 14698520779) (lf 131955086458956) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 999876089398689804) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 8191345269503022563398) (lf 3375457) (lf 3375457))) (node (node (lf 11745452171) (lf 1144009971319865390) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 139654620758136) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 122055320911886) (lf 2056437) (lf 2056437)) (lf 3490021381))))) (node (node (node (node (node (lf 155659) (lf 8926117932) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 9150404811357684154414) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 9371927891819419615318) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 82473304375316) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 981884783385329718) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 13690830900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087639) (lf 1044959918052671508) (lf 6376087639) (lf 6376087639)) (node (lf 68727329366109) (lf 108861986488346) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 16107044869) (lf 14429659287) (lf 14429659287)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1044959919931719728) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260711) (lf 8117396146029278461990) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 131948911951916) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688581) (lf 8855401037858544992332) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 8191327260602071187536) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 819750798618968110) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 1116988373153202222) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653084887) (lf 1035953266943115364) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 8117360107336654782484) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593089371192508422) (lf 1105978) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1515577) (lf 17046683700) (lf 1515577) (lf 1515577)) (node (lf 6376104017) (lf 124805710135328) (lf 6376104017) (lf 6376104017)) (node (lf 9408965512754617893054) (lf 936845484885409824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5973155865) (lf 1117010364392734806) (lf 5973155865) (lf 5973155865)) (node (lf 1630279) (lf 13690830906) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 15235317828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 7969876242132420296752) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 139646432919596) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1035945568885194830) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 8191345237617185357836) (lf 8523735119) (lf 8523735119)) (lf 3285391))) (node (node (node (lf 319495) (lf 1116988374160179246) (lf 319495) (lf 319495)) (node (lf 62125695672337) (lf 8855419035764380090414) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901657) (lf 124803965255692) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 7674539171474529533974) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456911) (lf 13691314252) (lf 11879456911) (lf 11879456911)) (node (lf 1116994424628641944) (lf 139646433460276) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 811043) (lf 127558583386144) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 1044943972181000224) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1117018060974129252) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 1015866) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 16846094424) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 8191345261806441168952) (lf 3195205) (lf 3195205))) (node (node (lf 1384489) (lf 1015852) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 1144050653250650190) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312604388730732592) (lf 6493992582353198022670) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3449251))) (node (node (node (lf 1187973) (lf 131948911951877) (lf 1187973) (lf 1187973)) (node (lf 12282388643) (lf 1144009971320455214) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350227) (lf 1022413881966198798) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641238713) (lf 8117423158830949711894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403111059) (lf 8926494798) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 1026920777310126134) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (node (lf 3211543) (lf 96768029491236) (lf 3211543) (lf 3211543))) (node (node (lf 12819062927) (lf 139646433460229) (lf 12819062927) (lf 12819062927)) (node (lf 15638012101) (lf 1144050653250650170) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 7674512144379207122956) (lf 1958115) (lf 1958115)) (node (lf 3424599) (lf 8191291225207982391364) (lf 3424599) (lf 3424599))) (node (node (lf 12416524453) (lf 1144046255204073516) (lf 12416524453) (lf 12416524453)) (node (lf 7583965201) (lf 136354743648356) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 8117423154432903200782) (lf 958547) (lf 958547)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 119855827861548) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 95665833590830) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 1080981566635507798) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 828743699054985236) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 1080963975187660854) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091751) (lf 119852807864372) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 1022407285433204758) (lf 8523604055) (lf 8523604055)) (node (lf 1711436586065690716) (lf 122056126218266) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14429905047) (lf 16643981319) (lf 14429905047) (lf 14429905047)) (node (lf 8338874188302428700867) (lf 8855419040162426601526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 936849884207251512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440941) (lf 108862791794726) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 12214255660) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1080976069077368908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 7674674273965792755724) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 120960238452816) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 918829990421299246) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 119858445107246) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 9372063007504822370404) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 7969822183543728963604) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 126452763508794) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 1035947767908483124) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376005665) (lf 138001057775648) (lf 6376005665) (lf 6376005665)) (node (lf 3326211) (lf 11811553312) (lf 3326211) (lf 3326211))) (node (node (lf 12416393365) (lf 1035947770123173978) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 117653516173370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 15235334214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227961) (lf 114361021104176) (lf 3227961) (lf 3227961))) (node (node (lf 88859811084653856798556166) (lf 639020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 1080983764853276750) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 6493920524759159963662) (lf 17114734831) (lf 17114734831)) (lf 3457393))) (node (node (node (lf 1368199) (lf 1144009971924451374) (lf 1368199) (lf 1368199)) (node (lf 11879702697) (lf 8855464071760653877294) (lf 11879702697) (lf 11879702697)) (node (lf 136354006221000) (lf 1022418279878557708) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577781975) (lf 855766396733489174) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027202705) (lf 1144026464464650316) (lf 14027202705) (lf 14027202705)) (node (lf 11585104749883086422042) (lf 981884780365168694) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859747) (lf 1022408385884373028) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 999913472794427424) (lf 3162383) (lf 3162383))) (node (node (lf 14832328853) (lf 1080990363332509798) (lf 14832328853) (lf 14832328853)) (node (lf 5436416069) (lf 117656066375738) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 16846127196) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 108864402407486) (lf 3342661) (lf 3342661))) (node (node (lf 7046766631) (lf 1144031961552699436) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 131955757547606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856721) (lf 7674593210272011567118) (lf 132507057856721) (lf 132507057856721)) (lf 3219847))) (node (node (node (lf 1253521) (lf 139646903238708) (lf 1253521) (lf 1253521)) (node (lf 64324987297813) (lf 1035927976698888244) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1044959917650018318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 114359276273686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161240211) (lf 14362001413) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 100063880265782) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563297027211302) (lf 1044959919260631078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))) (node (node (lf 14966513807) (lf 95661001654316) (lf 14966513807) (lf 14966513807)) (node (lf 1663051) (lf 1026932871938031692) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 7674521151578461880332) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 127556503011396) (lf 3359067) (lf 3359067))) (node (node (lf 15637881001) (lf 95662746533934) (lf 15637881001) (lf 15637881001)) (node (lf 131955422757064) (lf 136354877866086) (lf 131955422757064) (lf 131955422757064)) (node (lf 974931) (lf 8117459183229922230286) (lf 974931) (lf 974931)) (lf 1089543)))) (node (node (node (node (lf 1597573) (lf 131950321729580) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 918829989817319470) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215151174) (lf 9371972930014716657754) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 999880487445200916) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 1144014369836744758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 139646433083444) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451407) (lf 1022438071759241238) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 828753594659684384) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 1015815) (lf 2214797335) (lf 2214797335)) (node (lf 11953940559313576148996) (lf 8486529194683838267446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 15235219512) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 118758396592166) (lf 3457327) (lf 3457327))) (node (node (lf 29140078370853) (lf 100063880069164) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344237589254090412032012) (lf 15301640270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 104463000387596) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 120960775323736) (lf 3211625) (lf 3211625)))) (node (node (node (lf 565253) (lf 963865986829303854) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 136351119769646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1117019159747559526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 104463537258516) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 136348502523962) (lf 5435957263) (lf 5435957263)) (node (lf 11511025036863824265240) (lf 1080989262411497524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973352481) (lf 124807857881120) (lf 5973352481) (lf 5973352481)) (node (lf 3383707) (lf 12348489760) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 119855828140122) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 136347495546938) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 1022438075651555408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391803) (lf 122057602613296) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360931) (lf 8322138156) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898132620) (lf 125352647884878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 6493929531958414721038) (lf 17114718383) (lf 17114718383)) (lf 3391859))) (node (node (node (lf 598033) (lf 8926117940) (lf 598033) (lf 598033)) (node (lf 132503030849681) (lf 8855473078959908634670) (lf 132503030849681) (lf 132503030849681)) (node (lf 1117012018962432152) (lf 1022435872064864268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 7305658333195195957270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 117656804573262) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 1144014369366425654) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 1130507971080994852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 14496235552) (lf 3293455) (lf 3293455))) (node (node (lf 1220749) (lf 126452763689062) (lf 1220749) (lf 1220749)) (node (lf 7047094345) (lf 119855089664058) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 6493893502061884063756) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 8191327250706466537534) (lf 3342663) (lf 3342663))) (node (node (lf 3825606697) (lf 1144034160575987756) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434573) (lf 125358956118106) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587536) (lf 6789194530728616263694) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441021))) (node (node (node (lf 1646745) (lf 100060793061381) (lf 1646745) (lf 1646745)) (node (lf 11363716796102272647188) (lf 5234966580) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 137998641659924) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 792718200034033690) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1243022086067363844) (lf 14630821978) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1564849) (lf 125356540198966) (lf 1564849) (lf 1564849)) (node (lf 9076870068535266394310) (lf 1022421580829409328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 114360215797796) (lf 3178785) (lf 3178785))) (node (node (lf 122056126677134) (lf 963865983540641836) (lf 122056126677134) (lf 122056126677134)) (node (lf 6107521091) (lf 119860458373196) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 792710503452639244) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 114362497499206) (lf 3490139) (lf 3490139))) (node (node (lf 3959808043) (lf 1026916379263402030) (lf 3959808043) (lf 3959808043)) (node (lf 131955422724240) (lf 16107143280) (lf 131955422724240) (lf 131955422724240)) (node (lf 679987) (lf 118756785979406) (lf 679987) (lf 679987)) (lf 9060712453)))) (node (node (node (node (lf 1597575) (lf 9060712492) (lf 1597575) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 981880382318821422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038389123694614) (lf 1117012562677792858) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 90169885884436) (lf 8121131109) (lf 8121131109))) (node (node (lf 918813498284261508) (lf 5234966535) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 15435874356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587355) (lf 1044959918455324698) (lf 17114587355) (lf 17114587355)) (node (lf 1148555360443678942) (lf 1044926379994693664) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3825410069) (lf 17046757502) (lf 3825410069) (lf 3825410069)) (node (lf 918844288368394372) (lf 1080963974449463350) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404901) (lf 1044959920871243838) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 101166881374256) (lf 3309873) (lf 3309873))) (node (node (lf 92370051022980) (lf 119852807700524) (lf 92370051022980) (lf 92370051022980)) (node (lf 100344827939109294114897932) (lf 1015886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584210991) (lf 7969930265536739541004) (lf 7584210991) (lf 7584210991)) (node (lf 3391851) (lf 127558113624156) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1613957) (lf 1035923580867362862) (lf 1613957) (lf 1613957)) (node (lf 26941189365777) (lf 8486466139891008454702) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973401673) (lf 1022395190134030348) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 139646432919559) (lf 3288604689) (lf 3288604689)) (node (lf 12416639129) (lf 131949717749812) (lf 12416639129) (lf 12416639129)) (node (lf 1585318751787155488) (lf 124809065988128) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3260681) (lf 12751192096) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 1144034161180262490) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 15301640250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 1022438076188426328) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162431) (lf 107764488110136) (lf 3162431) (lf 3162431))) (node (node (lf 8486285992611741450374) (lf 15301640236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 1144040757645852750) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 936826793187606542) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619))) (node (node (node (lf 1187975) (lf 119855827861556) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1080959576402952238) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 1044959917515800588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456473) (lf 96767089967126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 131950321729614) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964668462) (lf 9371864823832450269238) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9003074085041039229092) (lf 1022439172210409508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 15570108448) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 131950456045680) (lf 120956615032972) (lf 120956615032972)) (node (lf 14564270279) (lf 1144039658134208570) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 666609712812425228) (lf 1941731) (lf 1941731)) (node (lf 3457359) (lf 127556100358206) (lf 3457359) (lf 3457359))) (node (node (lf 11879653543) (lf 1117019159478976556) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418185) (lf 14630748250) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367650955440) (lf 8560081961807954444302) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3359103))) (node (node (node (lf 1006739467) (lf 12214902838) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930775) (lf 131948912001076) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389369933) (lf 936830092997951508) (lf 8389369933) (lf 8389369933)) (node (lf 1007707) (lf 96767358402586) (lf 1007707) (lf 1007707))) (node (node (lf 10256777027746147745798) (lf 15301927012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1597507) (lf 12214829110) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1022435874480783408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522851) (lf 122056797306916) (lf 3522851) (lf 3522851))) (node (node (lf 158331889188880) (lf 95665833492524) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758980235) (lf 136353133035596) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 9395503116) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 120959567364166) (lf 3408225) (lf 3408225))) (node (node (lf 95668988559498) (lf 7527091332868290822190) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586579) (lf 17046683772) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 127552879132686) (lf 2007267) (lf 2007267)) (lf 8925904940))))) (node (node (node (node (node (lf 286731) (lf 1089580) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 819750798014988334) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1026938371106963542) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7674539170375017906196) (lf 2023635) (lf 2023635))) (node (node (lf 13624254603) (lf 1026920779524898870) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1080976068271767604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087631) (lf 15234924564) (lf 6376087631) (lf 6376087631)) (node (lf 14020088513050675347548) (lf 114359544709146) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159251) (lf 16107217008) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 963870384137617462) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 15235153968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 101166210285606) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 8321925164) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 9371927886321861476428) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 8117360102938608271372) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 8560262142076933308496) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 819750798753185838) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 95665833754670) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881943) (lf 9371981942711529554020) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114405) (lf 8191147083631627206676) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745239183) (lf 117656804573242) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813353) (lf 1080981565829988404) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376103969) (lf 137999849668640) (lf 6376103969) (lf 6376103969)) (node (lf 3162371) (lf 990888681219162144) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 117656804884566) (lf 10268893333) (lf 10268893333)) (node (lf 47834058006599) (lf 112158508154938) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 16845930564) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 107763951239216) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199971) (lf 13690830892) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306960662733) (lf 1080981565829988430) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 120955675049996) (lf 8523735087) (lf 8523735087)) (lf 3375473))) (node (node (node (lf 581639) (lf 95666438111278) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 9150566940944269787182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 1022407284762116108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 84672461881366) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940559) (lf 1026932874152804428) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751532957909034) (lf 918834384642457654) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876195) (lf 811040) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 13288128544) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 125353386279012) (lf 14698111115) (lf 14698111115)) (node (lf 5436416071) (lf 17046683706) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1022439175968505948) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 120958627840056) (lf 3227973) (lf 3227973))) (node (node (lf 2751782949) (lf 17046683692) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 139646433460302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 8560027918612425900046) (lf 132507192074449) (lf 132507192074449)) (lf 3473785))) (node (node (node (lf 1253509) (lf 136348368306228) (lf 1253509) (lf 1253509)) (node (lf 12282388627) (lf 918834384642424884) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 1022425976594284558) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905641107641) (lf 104463671476246) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 8322138119) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 1035927976699084854) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1022425978204897318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227927) (lf 7010591500505180471332) (lf 3227927) (lf 3227927))) (node (node (lf 14966546575) (lf 139646903238780) (lf 14966546575) (lf 14966546575)) (node (lf 14564335817) (lf 139646433460282) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 8191020978444014092300) (lf 2056431) (lf 2056431)) (node (lf 3473751) (lf 114362363281476) (lf 3473751) (lf 3473751))) (node (node (lf 15637749925) (lf 136347764326444) (lf 15637749925) (lf 15637749925)) (node (lf 101553901283135817486237712) (lf 15301836900) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 8560145012202737745934) (lf 958515) (lf 958515)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 1144009971319914542) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 1144031961553010774) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 855765297221861396) (lf 2056371) (lf 2056371))) (node (node (lf 7453250302387237781643) (lf 1116992772206690358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091735) (lf 125351037091892) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604047) (lf 1022408384944848918) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675347548) (lf 127553684439066) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 16644104312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1022438074040942648) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 7969930279830390702118) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 963870381587218476) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 9372026965513663807564) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 8191183108030599725068) (lf 16175177957) (lf 16175177957)) (node (lf 3408231) (lf 122059750096976) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106501) (lf 95666437734446) (lf 106501) (lf 106501)) (node (lf 7010555477762724118670) (lf 125356003328046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 1144039658134405220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 8117396136133673811988) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 131950321729594) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 1080983764853276724) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241853521) (lf 124807320944672) (lf 6241853521) (lf 6241853521)) (node (lf 3416479) (lf 855785088431357984) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1080983766396960858) (lf 14563877013) (lf 14563877013)) (node (lf 98531217785703672605851654) (lf 119852807864378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 16845946950) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277113) (lf 118759067680816) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120682653817520134) (lf 119852807864364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 1117012562409111630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 8559955861018387841038) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 1630343) (lf 100064484048948) (lf 1630343) (lf 1630343)) (node (lf 132503030849705) (lf 9150611976940543574062) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311374549144) (lf 1022421578413490188) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577781943) (lf 972859988789952534) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845489248256140) (lf 638981) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 94905178124557991190806554) (lf 1080963973643714614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1022413883442593828) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 13959299104) (lf 3211535) (lf 3211535))) (node (node (lf 1269901) (lf 1080990363466727526) (lf 1269901) (lf 1269901)) (node (lf 5973286981) (lf 1144031961552699450) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 16846143582) (lf 909387) (lf 909387)) (node (lf 3162439) (lf 7969930293024530235454) (lf 3162439) (lf 3162439))) (node (node (lf 3288670245) (lf 1080983764853276716) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 136353804124246) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 8117315068041846112270) (lf 132507057856689) (lf 132507057856689)) (lf 3375485))) (node (node (node (lf 1384593) (lf 139647037456436) (lf 1384593) (lf 1384593)) (node (lf 11363716797751741530148) (lf 1080963973643681844) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029609626) (lf 15234875406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521802424) (lf 118757322850326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7748434236364146507923) (lf 14362386518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 1144014369366589494) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 15235072038) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162395) (lf 8117450188125295378468) (lf 3162395) (lf 3162395))) (node (node (lf 14966841495) (lf 95661404307500) (lf 14966841495) (lf 14966841495)) (node (lf 5302231115) (lf 112158508171340) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 82472767504396) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 7969930297422576746566) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 11677368366) (lf 1400875) (lf 1400875)) (node (lf 114912656949392) (lf 15436054630) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 108861181181966) (lf 974899) (lf 974899)) (lf 131950455947269)))) (node (node (node (node (lf 1138823) (lf 131950455947308) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 9371864819434403758126) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151126) (lf 9150621008329054142554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 9932374036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797121270329483268) (lf 1144014369970962486) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135801968320663) (lf 14362001460) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 1044959918186889238) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 855775192826560544) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410071) (lf 1106044) (lf 3825410071) (lf 3825410071)) (node (lf 11953940561512800755716) (lf 9150620988537844842550) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751456828358694338600) (lf 16845832248) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178801) (lf 120957419880486) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 5234966572) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827885064449117683724) (lf 15435874382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 8191237151226128269324) (lf 7584211047) (lf 7584211047)) (node (lf 3228009) (lf 122060286967896) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1155205) (lf 981880385338818606) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715618958) (lf 11677958190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 9372063008604333998182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 107762072190996) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 8926494778) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289750265880) (lf 125352647884852) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585318752055656528) (lf 138001997414432) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3178761) (lf 936853181466918944) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707979) (lf 1144034160575987717) (lf 50031738707979) (lf 50031738707979)) (node (lf 127008023044291) (lf 8322138170) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 999913473130086480) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 127555160834096) (lf 3440955) (lf 3440955))) (node (node (lf 127005338427555) (lf 139646433083436) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854107422429315212) (lf 1144039658134208590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 82472901722126) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3424627))) (node (node (node (lf 598041) (lf 9060335668) (lf 598041) (lf 598041)) (node (lf 16174686377) (lf 9150620984139798331438) (lf 16174686377) (lf 16174686377)) (node (lf 136354006106264) (lf 1022438071088152588) (lf 136354006106264) (lf 136354006106264)) (node (lf 13872496543863466164312) (lf 8117315072439892623382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 125353251864654) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705583) (lf 112162400469046) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 1022425978070679588) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178773) (lf 999920069864292384) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 126452897906790) (lf 14832279693) (lf 14832279693)) (node (lf 7047159881) (lf 1144034160575987770) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443)) (node (lf 3457357) (lf 118760007204926) (lf 3457357) (lf 3457357))) (node (node (lf 7046832169) (lf 1080989262411497516) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434569) (lf 126458467762266) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 7231916388498450808846) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3473789))) (node (node (node (lf 1646761) (lf 100064484245558) (lf 1646761) (lf 1646761)) (node (lf 1499191) (lf 475188) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 1022407285298987028) (lf 6241869901) (lf 6241869901)) (node (lf 2056315) (lf 999883785980084250) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 14630838362) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308721) (lf 126456051843126) (lf 12819308721) (lf 12819308721)) (node (lf 9076870068535266394278) (lf 936845486160740400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 118758262374436) (lf 3211553) (lf 3211553))) (node (node (lf 122058542629014) (lf 981880382318559276) (lf 122058542629014) (lf 122058542629014)) (node (lf 6107521035) (lf 125358016593996) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 936825693675978764) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 8560262136579375169606) (lf 3539291) (lf 3539291))) (node (node (lf 3959775243) (lf 1035923578652360750) (lf 3959775243) (lf 3959775243)) (node (lf 1080978823225868432) (lf 139654083887216) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 8191345238716696985614) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666437472300)))) (node (node (node (node (lf 1204363) (lf 139646903238700) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 1026916379263615022) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110882003) (lf 9372063002007264231514) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 91269397528596) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 9060335674) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 16107044916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587351) (lf 15234973722) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 11140382752) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972893717) (lf 981902375571374166) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 1116992771468492854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 15235268670) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375413) (lf 8117423173124600873008) (lf 3375413) (lf 3375413))) (node (node (lf 1026913085091496068) (lf 131948912001068) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510062301387) (lf 17046683726) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 127558247841886) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 1080959577006932014) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 8855401021365870575662) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120901719) (lf 1022398488668962828) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 120956211920916) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 112159112151116) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 1144046255204073524) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 124809334456352) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 891820483057057824) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 1035953267547095140) (lf 1269899) (lf 1269899)) (node (lf 1035945575462789254) (lf 15435874362) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 1044959922616074328) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 15435874348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232238784527) (lf 131949717749838) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 990869989521358862) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375481))) (node (node (node (lf 1253511) (lf 125353251864628) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 9372026949020989390894) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 15234859020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 7969822184643240591382) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 131950455947342) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 12214452278) (lf 12819292335) (lf 12819292335)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293461) (lf 7305658340891777351716) (lf 3293461) (lf 3293461))) (node (node (lf 10403111055) (lf 1144046255808168048) (lf 10403111055) (lf 10403111055)) (node (lf 15638012103) (lf 131949717749818) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429)) (node (lf 3490127) (lf 7674737355146901635140) (lf 3490127) (lf 3490127))) (node (node (lf 12416524455) (lf 126452159529004) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 139652607492186) (lf 7583965261) (lf 7583965261)) (node (lf 1085497268139327664) (lf 96766553096206) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3383707))) (node (node (node (lf 1812045835) (lf 12214919222) (lf 1812045835) (lf 1812045835)) (node (lf 65425170178103) (lf 8321974324) (lf 65425170178103) (lf 65425170178103)) (node (lf 14832853197) (lf 1022435872601735188) (lf 14832853197) (lf 14832853197)) (node (lf 1007675) (lf 101165404979226) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546404981246148614) (lf 15435874309) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 139650191573046) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1022438073504071728) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 127554355527716) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1144009971319816236) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 13691224140) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 7674584201973245181964) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 122059079008326) (lf 3473761) (lf 3473761))) (node (node (lf 26941055131661) (lf 100067235512366) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 8412697199984778100822) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 675621310113693716) (lf 2007251) (lf 2007251)) (lf 100064484048940))))))
set_option maxRecDepth 524288 in
private def p26149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42e6244891721632ffc6a786830d021284225909ca1570b54503c2d7140d42a62b385d70bf6180c8544ce5835233925ffc6030ace17ec29a85d512970d9c3354929999617ec30190b10cda19bc8558be71a2e252c5ff89291a7602fc68b81210bf6180c33685350cde12cc2568d4d1a9e1a0c240844f0706056c0ac81530816109c6308c891942326c017807f01aa010c04980fd18131b143e686e49253048429a85370d06174c68480bd18123534240844f07060fac1d4815902a6102c4948c6119123284244802f00fe03546a78093084e1b1464d87cd00861b9407e4c098d0630225ffc94b0bf6180c858866d0a4214d433790ab00be112c0958bff1935302623c8bd497ff1a0c34084a1067e353c6978ba308262ffa4a5c6030bf642c433790ab0d061a0460a894b0896302424290b692971a0485585fb0c0642c433685370a6a42b43418c15129625245f38567213a176c23c83eb0902353285bc4a11a9d24a6495892900f12e8e2498495174542d67e08726a16342ac17982bf21623482859c4b11a9942c63408b3d17d20b5457a46bd8d7a03c43d286dc8ec31aec3de8760a15f15cc2b38ff500f2012411c50ad9292252c03c50ab8c06159c2fd852b0bae42a617c866ca14f031c03c50a58fca1e4c82b50a3826201e2850c25305f5427e24a8ba8a13b096412b8078a13716bc11a42cb8596118c39d87410eed426634086470b621a7a3b2c7c50ec90fce1f9876ea12f1e0c3af5095819a01e2849c7410e751cae39587938f5e1e4a848c14102ed407e33f82d5203d423e3ee87330d2b19ec34a85ef058d42367ec87cea11716fc11d8230a1130fec242845ca10f1f4c3be502589864092842c6330b3e1a4a841c56d0c2211c282bc32b09d1410e34390428f3b14042df476f8ede1e7482b46ef8f961bba840c6fb200f401c02c507f8df21cb63de872c8e631de4398507d87f6105a83dc5910ba941e62cc8692a0ef16bc2ed50758f3e156234ec5ad0d3941ce2d782308d5f1abc3e850358cfa0dc42c490348d6b1ad43e78688a0e31f7c3b650438cfa118422f854f20851a6633d8698a0df1df425d506d8b4a1a62835c5ad0d451e0631b86968d0f19e43ee87e10d6a1abc3e7876f0d0d1ace35987808d0f118422f854b0bca1a1a82fc5990c6e1a4a228c58b20be1a4a226c44d00ea1142834c651021a0a8a21bc7a70b8110c621b86070861419e2d3867b0c6e0b6434a50658cf61a1c831d02b20c319ec319859f0d2913b626184eca0bf40ac346505d85da1a7a82dc1e103b6137282cc4c9099a06f282bc45d0be2156282ac6b50f361562829c68f0ab21f3c3ef879a8eeb1acc3ba5051892a19ec82786870f9e1ad43b687dd1f8d413e24a83730b4a19ec2f085e50d26412c22e504d8fa61dba1bcc37d06f200aa825c3f30edd41261ec85c0a08f0f642de5045a0521f8a821c5ed0d25410626584cd005540fe1ff849b08e540f631a84970d251d5e3d78756a07716fc81cc7d10fa61ea2773c1d903a63b9a81bcfad0f4d40d63f086af0ede1f7435a87cf08f61a1c2f2845ca06719ec34a50318b2615da817c651021a0a72815d0150fb91c4e26185590f3a1abc389878f0fc2087427683c50d351ac626187350e721abc35887130f1e1e7c10e902b09d940b630a8438a0570f0c2ac50298f8a1e42813c1f1047e086a7d9cfb30ab1409619584eca0471a6c809821aa04315643b987af0f3d407e13182c6a03b15342ab85c104220f2a80dc3ff0ca2126c08684388d2719ec349501986c6115a80bc76d202b1f7c3e747158f5e1c52809c7150f5e1f92808c1bb0b6606fa807c0dd01ed403602681bb0b663faa805c645057e19c2804c2b700b21cbc803c7a50d79401601d81db030a067a801c6d920031f3437b4fff87fe11b27fec0b702f93fee07180e10c2d3e9e3278fa69ff3107c21286169fe73fcc75081d91d553fce0ea81d71d653b16277835f1fe53b060278ff89d7f3afc76283451d813afe1a583511d7d3fe618483389fef3e9419f835906b60eba7f9c04d1fe53fd602681df00f13fce0df802906793fc61ad83f49fdf013c1af80789fdb3b742dd8ece9fd301347f44feb83b601340c281be9fd306fc00980789fcf01340ee81c08e9f1f2c3a74fe58d0218fc7f1c5b505ce1a7a7f0c2c1058601e27efc36900f13f762a3854d0bee0b1c3db87c50e6d051e036844e828b05140a3802a9fb70ffc341847306fe0cea7ecc7df0e653f5e33d82630c6e0b3c7e186949fab040c0bd4fc59f8a12da1f9c6af0fc10fb61f6807107e53ea67d484729f77130431285871f75089e0bb822702e93f4e26384da9fa31b9c3de86d09f9f064c7e6c23b04093f2e341837b08e13f2608681769f8f19ec2d283730d2617b422e4fc59f5a1dea7dfc6230b161a227dbc67b1f6d0b2633d8fbf0d6a1f3c16487350d5e1f847dbc6970d3217842a2868885930b242f38fb69f871f847e0c7d30e693efe33d87330fba0b242f786969f7b09841634fbb832e13527dcc3d3096d3ede165854d0d113ed633d876d0ede1ad435787cf0fc21a1c2a286929f671f4c3ce4fb184c60b327d7c30306b2189c1904fad8fbe1f727d5c6b30fcd3ea6202840700553e9e26485b3037213f27d2c30906813e8e32586a49f43122c1b7832b078d14ee0fa81f312f514e629c80770a75) (q (ReplayFast.packedGroup 6 0xf423d87f71006203c76f85830d69430e2ff84210cdd42fe01d8eeaa16f13043c2871f09a609bc27f82a50cd942ce31090b18b0642be33c8688a15313246e150a58c7e202a847c4c10f0a1c24269820509fe08ec2eb501584de081439190018f5e1c3a7dec1971dd104e637781388d1719e43454edf83ea3ef26e1c5210c821db26a2c5211a5f16ac2eb4d038d124054847475d8f5e1d72678c4930d251ad635a873299cb09a430b4ce38cfe07d416982c699ab09bc3c487af0e452ac60d48ee08e1b1e1c3e2870c92671c5439c4929838e33b2465cab100b1202e2d6869e8f3f0afc170829a8f230afc17082fa8edf1f7c39982c6878707c42c3819707851db62d584f68e27127c34e46778eda1f7c3bd84b68ae716bc12985d6878718cc2d2867b05b206a46e18edf07861c4a2b3c2bf0c8a19b223dc4c708f5136e3c887c50eb511ee313852b09b50fce1f98037007a42a429084ff12521a0c34086770ae615c42b3879f079e174c23d83b708ea1dbc4058cd5103d202e2c1868319aa2014828880a8edf13044998967116e255440d88e503e618cc2cf858709120dcc3b787d30eb21e3c3f083cb09d61a6c04f8219034a08cc423447b8a421a0c34086771196244c2c284c10d061a0433b847a99ab00dc01d8c8299871ebc3c44c839a12338c1008c609197130464188ca97ff11e45ff479f87e600dc01e90a90a4224a426086830d0219dc2b885670bb60ecc3cf8c838b0611ee310847a97ff1224228447b9146201c4608919120223d40f9859f06e211ec829479f898224cc4b388b712aa232c319859f04a616141b8881b108e07cc16b85590f3e1ebc3f2869b092a23925d0c59f09d11aee3de86bb00b11d863b0805895b71e1c3e287d48dab04a403c43f3925242a41f986d51742159c2ed8bff0d061a0430185fb04b242747f08adb0cdd088e11181bc98b7108c214817a8dc71f2c3714c058f261dca5d0c5830092013c5d08669180a320c62d47b58fa61ed42fb4c839a7634bc1de8c7098b71834025804f0c0610d446a8d45081e34ba602c04b19352e86026804b0d061a043078603053e2e8464d8c050502345a602c04d19e12e86442887b112e283623c90508dab24a48548bff141a180c2fd86d50cde174c5d08fe08d7b1af402c4c03a1621b9a5d0cd451a12183430185730ace012c024804d009e326c6388cf1046634bc21a8215081e20d236cc7cd0db128365ff892921521b541f58d45141a332a558d09f0d712836341848121651b562e985210a6e133c34185b90ca619a45d0805d015a032c06383eb15620c8c24086d51a9e283466546d58daa108c69746d5808e345c6848d271996318463881d5006a0d14090807d0daa4024106821504ee07046784ab18d061a0455846d58492028c38e87790da92e8633485d30a6e2e842b380490ae60134119804b0c06183c14f8d171a12326c6388cf1050208544134bab81a603f25d0c6830d0201e456dc44b156312844b5cd4f0d0225ac503c485090e12245d5496b8d061a0440ec81d180a122c5d9481d891a123c5d043f3a152148429b84ff12522ffc2b38ce50bb60fcc40e486997ba11dc5bf481d903a0b9430185fb0cde159c2b9860f0cee1a04341872710d228dc4b580c700f20444225812f1806281a506c4a71a99281e06386830d0202ac1f784a100f602141c18d031986320c62d80bd0062024c0be86c5a0021b124b5c603103a159c2b9860f0cee1a04341872710d225ac6788c71042a34224b5c2e1038121a6260804b0092013449a896b12ae08cc14f859f0c66212444981a9091242bc275481d9a421c9e16882fa87e7159c67285db17fe0fcc15f872705a215cc2b3881d046a031c7f0481d8d0220744348b6713a70b64506486985aa0b4c532481d8d021cd65698a0716451c9e16886810c1e180c025804d12d622e415182d511250fce85486690ace33942ed85210a6e13fc4948bff05860afc26781a307e6207439a886887e7133c0d184c10d0219dc306860300f20fac393833f13a60fcc07c8ab10e6a2b148528ab89563277c85289e893a71a0c3408ab10e6a274c4f4849513692ac63418681158a2ac424a8a928e4f183430190b701f20fcc241842f18050fce15286810cee42fc2c387270e6a2b1455c863307e51cd60cb82f319a91c9e53f819719c50fce86081f30cee0fcc14387270fa61cd416343f38d061a0433b8b1116462b6c2cf869b08ee0dc41f950c184c2098c53850bf9346277c4ca89e90c6e098c2cf869b050e1f8c394c7c50e5142de34186810c1a180c85b50b98c4a1ede3e287b70bed42de21a8c03216d1b363e586cc8ed71dac858c7bd0df1300e3418681180630845e38491181d3396854892917fe180c2fd90b10cde0b0c67250a58c66167c21a90a5086542be822869aa14b120c192869b208a13a2672c5370a42180c2fd866f217213fc26086830cee18346728255215e01e47f782d10096255c21a859f0c66300c852892699cb148430185fb0cde42e415f82f7213a3f9c45c89571092224c16b8ce4a17b1e4c39c50b98d0225ac161909ca16342a429b90b117fe1a044b590b90d06096403c844b094142ee1698b22a1731a043418c211a9e121c5e350a58d364294474509f8f9a1b12601cc030926427a601cc03092e2ec2858c683217224d4858848f1761) (ReplayFast.packedGroup 6 0x40207dc04301f503ce01880f28147010405140a5808202920d6c045035906be02281ae835701140d540f5806203d218bc035062d03c601880f08f1b19fc7d8432f808e0cba198c04706610cb6023832c8667011c19946978cf61a5a275c4c309d51c2e3e9870a8f071f7c3c646ab8f4a1aaa3a4c7a50e911c163d287048d931e94364471b8f4a1c6a369c7a50da51d4e3d287528ea31ef43cb47478f7a1d1a381c7bd0e051b9e3de86e68db71ef436d47418f7a1d420c1c74103051c963a087248e231d0438847698f061da23ccc7af20e91e1e3d787ac8ef31f143e147218f8a1c823a6c7c50f0d1cfe39f874c8eab1cfc3aa47458ef21e6238ec7790e391c1e3bc87068dff1de437f46a98f9a1aa239ec7cd0e891a9e3e586a68dfb1f2c39e45f78f7617da360c7b90bed15663d185588d7f1e842ac41838dfa060a02cc6c100b11ae635f80588d6f1ae402c46ad8d6e0162007c6ad001d1aae355800e8d531aa4007473b8e761d0477cc7e90d353b1633d906c858f19fc16342cf8cfe0b3a166c67f05991a3e33c868e8d1b19e4346469b8cf61a6a230c67d08c1118e33e846288bb19f422e445f8cfa117a269c4c109a5135626084d48613013c184473389961cca6e1c6812149202e340880a8edb13243b64d038d0241aa34ec6810d3930960ed900c981701348084bb1898e416a5aac039201d2ac62d2903c92731a0c81f48cd8d063ffa45fc1e11d8922b63408fe2837701340dd41bd809a06f20dfc04d037d070e02681c2867b013c19e4341809e0d0219dc04f06750ce60278338867f013c19f48ab809e3e92350c6810d411a7e340869e8d471a0435146a58d021a9244dc6811f45070602681c088df1a0c237446d8d0611b2239c68308e511ae341846a88e31a0c2384191899a0642186c4cb061902ae02480aa89fb132427e410f8096043a04ec037013903de01c80f689bb131c26e44e1898e138227dc4c909f513e626484f889ef132427b44f5899213d20cec03b0339068e01d81a2833f00ec0cf41a18076068218fc03d063d0c7601e831c864300f41904323807a0c8a44ac6791f7d137e26384de89c7131c27148398cf220e235ac03b0d6911ee2c7847a91131a0c8414887809a4162441c03d1f5d21c61958f808d4f1a9c0074863811a15da42fc33d09960c2c30b48558c2e03bc429c56f0ada023c8204409803e1022427c59f09d51d7e33d85a507961a6c7d5875e86130c2419d484b899206e46e148398cfa19fc5aa48298c4e14ac33548118b0e065c10247ff8982130c61247fd86de0f4c1e547dd8c6618d460547b39bd20854785479b891e12345d447899f323be42688f688edf190c21985ff0cdd19d62478489176119ce33985f90ce91cce1ae836306191c8e09581290cdd1c7e22584348d6b018400d819e878319e435a405b87e6016c2b985211fca244c01e847b0ffa162c40883c11156217c443893f129207cc31182d50ffd0f06032806900ce15cc290806b1fd2094c2d784ff1fca0b9411881ef0aea0f043918733109e0b5438f47338c4213042c58679032e09843b784d3211e0b543c387df11121f1439987b30c661f5416685f70d1e04d422d83f908ea11c444147238c4213042c58679112a21b44ac825f0c76065c269908f0f0e1f7c3e287330f661f547d885f70d1e04d422d83f908ea11c449c43c18c4213042c585af0cf2214c45688bb10e2065c319859f04be134c847889b0f121f7c3d7878d0f361f743918ba109d6156413783c104f61a6a408c05b101f094c412471f8b1619e4310871f03e61dbc43688630fff167c3f5476f83e6065c130876f211d1c7e01d871f10a51ff602d82530ae614847f289130ffa2044401881f0c4620943ff82d520c600f423d90b1101d209615f882385be0bea3e8c2d705a622523cfc7ff0fee0b4c40143c38986168c31d90c880b70fcc489803d08f6016c85283c31046217c429886d0b061c3e31081f50e111a26322879e87870fcc02d90a5122600f423d86230786162c3448839115625240f8870985ae340a344c91307e6016c1e190a5032e1a24384882910960b5485f47098e121f42344c3f31226016c1e181970e1e209441482bf03e61a22387c91307e642943e8870f05ae2462387c1f1032e21c415f86898b16188c33c86890fae1ebc3878fcd05f51f4601d871f832e3baa384c2d305b222ea1e1c3c30fed1ac684387d087874294862880305ae207a02dc9130cf200f423d805b002601a4168871f04ee06ec85483c31046217c42988630b0607d413182c7035218ec2d186b110a90f0e02d80690026244c38f8277037642a41688679007a11ec863858b078620e4455893f03e23b7c0d4863b0b461ac446b43c39066244c38f90c7032e130400980110b16188c02d806904ee06ec85482d10cf2019401b8015007600f403581f115623b7c39987df0f0a1c243e7908f09aa082434785690b5a11d41c880ab06760edc46488bf07862332558c197215200ec55888aca19306a4275471f85a200f423d90c90b161c7c411885f109e214c0f8862105c621b4681c5a70fd719e4681471f8b160b4433c803d08f600b4329862305c221c444387eb104a07d41308edf0982065c39987df0f0a1c2438f84d309aa0814137827503ae0d4411e90cb823a4022864c7fd218f0b44862c6230cf2))) (q (q (ReplayFast.packedGroup 6 0xfec2ef51dba18a1a4a2efc47921a517762ef855b0bb91f7e26187dea3b311e480bc68f202e3eba8ebc62f08f210fc8eac68f20b6195a8e9c4990d4941ae2cd84c30a0e41aa8e8c7d70f0e16f2678c63519e1473e35790aea39b0dbc1e351cb8a1a195a8e4d0930fd240ca38cc0b9048e024484f87188f07195c3c184e8a38f40cc2a882c6a38b1de43d551c38a3a16ac2ea46c18f321b028e0c1e7034546fe1b28322a37b0cac55884970fca1d741e351bb88f23ebc3ba87d90d1946e62cc857f07be16f28dbc1f3058d46d627f823b0b7d46ce0c281baa28b45143f151b19f5a40ca8d7c593075e0edc7e980cb0a6614c403c51ad8f0e16fa8d5cfad0d2546a631190aea06f40dc34951a787fe1d828d2c9bb08f2271232ec6630cba185a8d1c219035506661358198a343043c073c0e901ce185a8cfc5b3046146768ca86aca1ef156c2b483b2877314f487b854287630ee42b083b0a33703cc15a87310dbd45ee1a282ff01e245ec188519989ce06b28cbc12903be0a4416251958dc603ea8c9c02f01761ab28c8c5cd0b8e15da376c7550dd9463e2d886a4a31b12d47cb518b86221cfc36551899e520f146ef518780da11528c2c3a907ed460e06583f4801703ec00581aaa3030d7c19f517f8ab615a41da517d938610fc4dc517b8e7e1b828bcc5bb1f3d45de03b806f07e945d62808312a2e719a42a0506986961aea816c651021a40b483451718c9e16cc0dc84f6a2df0e841d58576854307440198043022e401a14cc2a10c120a6247ac8d1092a23d28a4c0c3229103ae0758616a2db034c078516b8312067a8b4c4292161459e205844ea2cb03540785163885a0ce28b0c0050125457e06980f10dae1b8c3d6515d8dfe1b7a8aac07d22a91b3e84f86cea2b701b41f7512981e644a407e5159841a02aa8aac0a522aa1b3a378c0d7027603f437386f0a2af04d40bb5155a13e024a8a9c07f01221b0e09d86ef0d851a567d68fd90d290a7e3098605053d4546819914f9f860b1a8a6c1e3033d452e322829aa1df11e424490eea293021404e514788f22f5a8a2c7790cb11f263b487c8a28718bc21f848508294506318862f160d44fe2f782c6a27b035c07d513b816602c475251398102029289bc0bf016a36ea792c353069a3c9289ac031006a00cc70c451b8d721d1428d51338c66418482287a49f430d647d051318ef21f8a897cfd306363e82832c62120c944b6815868ca25703cc894c6d90dc9449e5578197139d44962d3869aa2471c841384b8587a62e12890c1d3200d447e30d868a8d931b2436e511d8c561a5a88dcbcd087e2fca88cc1b90545445e2c4868ca22b17b42a7845ca227097c14351118fce1f64887c6990d2e15142f0868ea19310ec86451018c5644025d5c5a7175544360cb862509a5442e2f7869a8f73192c2da87b8a21309940de50eda1da0b3204bc0b7012d441e0cb826e935316244d449d78b06162c4eb4a87950e0f4c548510586e616a41e65103a0961182880c68f20561a5a87fc64d0c2d2ec63138bb08aa7154c22e50fd8c4643e287dc63f0d41437e2da90dea1f3162c34750f78c8213f287ac25f0c4643c24d4c58b135143ce82283c28e5706a41e1872b050943c6261863b0f6d43be3438696a1db155c23050eb8c461a2a874c61b17e5439e05f9081a10205f2872c07700e6115a871c61b1fb943860ef81c0a1bf0b9c35250dd80da115a86dc1f304c20b323b0c37b08fe11c21f3c76107cd43663f086af0d1d435e2c186210d1d2ec63208bb0a1ab185c183831ca1a73ed422e854b0a9e1a3c8158692a1a31df43bd86af1f5a433e34785450d2543367d6845d0a9e1a4a864c4ff0cd5431e27f90b7864a13d25d8c51f09ea13ec2ad85b3176242dc0dd50c5a05642ba861c5b309e942fe0c4819ca16f061426e50b186060ce2852c47d1fba0f4c7e6cfcd0fb117de3b485f6a11f3b3c844cec7077a3702843c1e10375420e3ec868ea0eb413422e506d86221cfc02c506b8fbe195c3c1c7830f7d418e76a8ec7081e394a18dc59306363f4a82ec7b50fc1416e35787c0a0b304c422b505783da14f281fc61d0a06196281ec235046e07e40df5027882a1d943b8471d8e3a1ae2811cedd1daa195475a501d8d721c7412450119cce103c7ab500f83b2072c3de500d8dc61ab2165c1f305953ffe128824d00f13fde23b83710f453f1e23b8fc69fc70b9c351c5b50d453f7623e8fdb8b121a3a7ebc64911591f0e1e987c29fab1d743b94fcd8d6612da7e3c37108b93efe0f181a29f6307ac29e4faf86e61172125c6b90e3a092a7d5c58908fa41927d4c1eb0c4e14f27d2c43f0cad0b3e0fa82ce9f4707ac2a0475b8eb61d9420a4fa186060cf276fc625216d0b2e33f82ca97ff16a480e4bab8cf6408a228c67908a12e8633c8bfe909f1a0c7d445498a923f723efc63920ad1f4e0278ff68f9b013c7ed47cb892a3f1a3e2c2d51fad1f0e2d08fa08f7b130c42747bb8c0e430a3dcc68120b91ebe33f8ede8f5b010c5d547a589862e82389c6810e25088e02682228e3f190c38f47a38cfa42223d0c59d204d1e0633d87808f2f0b847ea44e9898613a20cdc033033506660198198862700d41894311806a0c4218ac035062902560178094812300bc0484093805e024a04bc02f012d03fe02180fe81fb010c07e41018086) (ReplayFast.packedGroup 6 0x49461b49282a40307b492851f7825a03da3efc5a10fbd470e2c791c2a27702d489d5137818244da807c633201d26a62be89a893af15f44eb47bd8c661ef23d6c1130f591e9631987a4844707741114717816609248fb8716a367076c8d9408b818a022a073c04101cd030e0619200a5630d8c8f8518f8c8e463a612c35b06110fce2af83f2830b061461251c985aa472480f52af83e60b5416350d9a1b246aa956d0c523554aae84987db0d151a7631f869ca5530dec23f846e8e27192438952a78a8a15348a852a58a56189c2b352a38c9e13f2950c49f231d428e1b5845683d307a4851529f83c6067292ec31d24ba0c823cac73d0f294a761ad833ea53742742a052998c9a13ea94bc07700ea06ec012810ea52b189c26e4863818a02ac0458862a5271b147fe40f584d603d2948c21524154a3e1d483eea51b0e0c1f7528b803a0c8238dc71b0df54a263218438a50f031c0554fdf83d63f7a942c38324854a0e2e98fa2a503031c1f750b584c60a2c85a82c6a4ff1924405439386de0e4a93ed0390b8149ee2ff86070cdd1eee21886430f7610ba93cc35b0675461e00280fa846f01c48c3422f846e15ac11745e98bd617a42ac52778a3e45c293ac7e90d3149ce2908672a4e3180414e526f8afa46a2936c61b23b549ae0fa87c4a4d3127435052678c5e10fc30d906aa4cb044c8b65263a13e48ea076c6d1241503ae07680eaa4c30e3c92fc07d015e024a92ec59309b948e617f9238a4b70d7403c52218102488292cc02f017e48b608a922ca4af19843338ffaa4ab0e0c91d523d8b720fb2465c07f0176232c91e52538dda0cc2928c1310cd20b12927c365064149361af833ca4970d6c19c5249826219a41b58452a48f0d7c19c5195a32a05f2922d23301e5490e1818359063949061d283eea47f0d8c227523d81760e34049523b80fe024a91cc34706591cc639886eaa46f01f405780a4a46b14ac2c785d6a0ff05f483f82b6a4671b6437b817c9fdf079c7f752318c961a82834c04720d1462e0c48268801b003400283912316024a917c391012548b602190808f1f1ed43c784eca0db011c17f906ca45707b429f522982364592913c3670256109c22752258432028a8f4c1db23d1488e37c817ca4430ef405246bd80621af290fc2ff09ce0cba90ec36707ed486e30d90ae90d3486c434847d16e9486e23c8868a43308841148576a42f03548bd5215881e03f2043c0cb0742021c04e46b981aa09ac079420b80da01d41fa859107dd080e101854d04150ad639882b4835f01141a584e70d721c1c0d751218066046402183572241484e19f834100e2008c055414780e2051a8afc11322bd48462c883b68117022c11080aaa1630d648584fdf819a3f7a907c225037a0084055520d86c20e8c18e520b8102028a901c089208147e6025804d053d32f609f904098d702c46354c7398e6047c65e4be3a40647e45f18be18a0e2f82904c11301a603ea901c4c923f214342818bea9253480c4948cde98ff048c08d8c7e8e5f401c32a872f0571481e26384cd229948160978456a407074c0e68ccc98a702dc05f8c52a403021405551ff82620d7422b51fd8dd203f28fdc7990e720b328fcc4c709922fcc5f2cbe50a022fb28fbc6cd014546568ca86f49a7b131c26688be996313446584d35822a03f2699c0470086324a65dcd33197e32ec65e4d339a6612d42598d3c9a6734d42588d32a3eb131c26681e7033d47ce242845f87f6117a8f8c4c709960c823a2c7450d71479e84f8090a30b350c69c84b519910c7e1d18361063d32ee2578cbaa2c71404802ccdf190a09ac689494b8196461238ec71d048d243606583ee91f714d42ea48f18c0a17f41b4894a917f07940cf48618c4a1344137485f898e132403a80730a79216e1b485d309e703341fa44f18b3218ac81940e78086039c6db44d78ab6158c11a4297825610a40874295825610a41ae845281cf01146e982970522378c07380471bde2d546d884d71bea04ac214835d08a6220c31386631bd6401414a8dfc89af2d546d880451ba60a5c1488de301ce01146e9885b04d6372480284d70c4e13cc6fe4297808e37bc14b84291bea10b46fd84ab1b810a5e07380451ba6011c6f788bf1bfa0a5c6fa885f00ea01dc0878025037e13c4486843f11e1217e14b8df5008e37bc0228dd3117e37f442f810f0252378c33984f290bf039c0238def004e009419e84f1008a374c8cb8de309e7195448644f1808e37bc0228dd309e217e4441862723ce37ac6e484d111f50a5e0238def008a374c45f8dfd01ce04ac1ae810f08a6037444186670c4e36c46f58de3200a0a566e4826b09a22182073c0451ba6011c6f78c7118de458c095842906ba114c14a810f004e039c279833c852b012c14b8295052219b4277885ea2c7458c6e051ef85ca0bea8b1d1631be947b61858340a3d7077c0df5163808a374c0238def18e231bc25a84ab1be637ec1ad9163085a3b0419f802700520c2c27784f109e6185c14a810f00e601b40dd8ff107de16442eb821f23c52d560938b54a3d306140ce514387f6450a4fac6230c4227d28f3c19f200a079c27b508789fa421c27a51e589c6079c7e94a1187be0f6450851e38ba2172c2bb51ab8c6e40ca3dfd1ab0f7d47861bd846aa3bf07940d151dd8b5614842ea45df8c6a)) (q (ReplayFast.packedGroup 6 0xfba987c647261d114e098845305894ee62a391a89a070ba468143e1817a0f829dbc1410ec14ed682687a2a767011c0218418a3a70ba48e951c98a3a137a86ec07121b9471628691c9238a411a9d8c77d096d4ebe8468ce2a08f166c82353ad85a627ea9d5c2e910154a0e1749282a62f1924174931699c7098c671512981a644a29d4c1f5058d4e9e2448c1aa74b10fc5e453a3887e2f429d0cf471e8212cc75a539f894205d29cec5990b794e6e05b9080935715fc4d553998b4a4b728e6c3d323994e5e2c189bc8e371c6c0be5395891e2da2145c04500860a2a97cc58925f14dce2b483b6a6474dcc39b53218b4a2e4a956c61f2559472e33f81f30b021e628e4c61d23952a0e1ef8a829f8f02f484046dfa7161254991419ba3920b54131863126421de439487211f8e45444c382ab0c3e4ab4138826f050e0a140e6819b0dbe49920cdc18103354e4e21f84b6a3933f1c8e4539186ae1aea9c7c2e5046147260f991c90b4a2e727e3c6310c364de237fc4891f8d066e38386ff035a13140cd538d8dc634d27dcc48f1f714e1e0f99386a717169424a869aa713169424b869aa6ff169c9bf537b85ca05da9bcc26305aa4a9c857937926f54e1e2cc91c8a70b15842b485d6a70719342d984f6a70301bc03682c4a6ff169451344f98b5613e2935c5a724d54df609e810902ed049e093810ea2270aac889537ba54e4ad29bcc7cf0aa23f6480f537783ea4dd287fc4c921fd4dbe00c936ea6eb0b1c846868ea67f16ac99f52a18b324a829b9c72104dd4b4e96984fca6e315f4347536f80be03da9b6c06d04b54d06025804902e5448e89187d489e34d0427850ff87fe43fa9b5c1a90e6e1ca4142536983e647229b3c12b2145431e2de90c7078d46d603780a72079154e3ea87cf0f6e41c42a941f983f246d29b2c5af0ae608bc0f0903ca67f163c99f536386d20fba86cc59921b14d8624e8d02a6bf11fc996535d83ea4cf29adc649262d4d6633f81f325bb0dbc96e535783c207029aac5a50d25412e315907899e3412c6785353899214e46a853518af608fc886870d8e1a20429a7c26104e94d3611d934b854a0bea83bc25320ed4d26130862b22a30b5c2d381f522a14d1e170902ea68b3f643c2534383f608e29a0c7e11f8246da99fc51d0bad4cf62d4836f20a94cee2d786830b224bca99cc2bd05f54bde1b992f6a66f094c1174c039806040299ac0bf03b242020dac1b505354cce30a826706fe11ca0a1c143070211ca998c49b02823f22974c4c325d11c260f9858b0e1146660ee9198a65f077412d532b8ca20ffc086849b0865099e1328266a3a74cac8e9532d82822332995c1410ad24caa466c49b119915567e085551f654cae1ff849908e5474e32491d2a653169c95a44ed835213b2993c5a720651db6327876ca64b16642be92b4a363169c8d887cea647412c7d753218e6e1f8c8e3531f82f605dc04480aaa5574aac3d7409580fa02bc04a531d886610c4200833aa637130c1b992e8a5cf07cc7e092e6a633192c1779268a62f127c35053158c960bbc4055313893a4aa60a092a8a5e70dec23f87611112101420392f30aed4b6e1ec859b25b54bd6069811325e9403680680fca62303e420b530f8b6213d2986c36306454c2e3c3877ea613130c2d083730f314c1e327829a9f9f14748b844dd9f9e1372392c68b0e4a1f6a2f9c56d0c2d15562aa85f3058d4c1607c81a5054546d60db91b4a607134418953018c4e4b1a97fc64109e94bf630086090ce14bee2c99294a5f30dbc3cc52f78b521e62382c04d009e13f22a7c1ab0e0a1ba21f0c3e1016e17042a78398a5eb44ac07d40f381aa03ca964c5070c5a196235fc63909860dcc248832b25921afa970c4c325c13396013802919c94bce0fd81f900550e4e1ea8392a5e30bac88c52ef8f261f7a976c4c30b421e62975c3ff0c2d4ba62d09054863300a418c92c684cf099c01552e7826a0b32972c64f09f54b8e0dc829aa5c318e43db489b834a0a9414d42ed8b6a0bb444d52df8c9a1db2064c0c901394b762c68798a5b71e1c2e052d98ab615a41d752d78a3e2ec632084f6860b0c1418e43598c4e147c5d884dd09c20d64181859306394b5609780f6a5a7013c19b802aa5a3077c0de445380ee114a8cfc1b9233d44663279118a59f141c61352cd809601240bd51e5863a47942a08fd2a597160410352c98ed21072963c4e323ca0672962c62b0c6a2f3a83accf107f6124c83a87e0a36b16cc11891b509ed134e2c1862109a511b6962814508da11bc203838100554b16202837f08d54b0e2648903208147ee33f91faa58316cc8b881b909fe422a923cfa7248e45c295fc55b0bf21a7a95ec5850b0e269a95dc14108e54ae60f8823f112a204495bc7110fb54ad68629032a56746a484687aea55f2f5c1b98b96a36f09848db4be18a1a2f82956c2ab0c62196294dc1eb25351e3e261878ea35f189c8d750d98afa4362950c57d255941b61a2906c835f07340d751bb890e46ea8cdc11d233541ae31c906aa39318dc8e4526d8c5649b28dec5a5237944be2c9912ea443098c95751ab8b3246aa07ac11d01e91ae608e86b8a43f02d4910521586a2487a907c11924294666062920ea2ab02bc8aa5173839a46620ccc1d1033140fe0f69172898b18b481f4183898a060a941c6472541) (ReplayFast.packedGroup 6 0x481c8fa85d6a33718142fe866e853f17f427f8567053d458e26484cb08520cf26c6c47d17012566263894912b132c62c4847d0d190a7e2638be909922fc42818bfa8447181430984c9099a0a74111829e986f32c4651486d8bfa517443684ff0ace30b2436cd511b1a30dc436945d0c0a184c8b1829b05be131c4f48c2f26a229928b1cc3728b136364368ac4990b30bc0cb89e890db21b461bc2bf0992131c29c8c3690db517413b91f91b1a51c443691631a263214a3a900519be07448cd80d101aa410409f8c9ca8eb131c26681a0a2c7517461685fd28e2159a4acc47508f2222460a486d898e132401d886d1292458c4ac547384d6466aa38c4c709fe51742be8aa50c4650643eb8cc30f0e51c48869047176d51c682389b6986f51742fe8567186d2e1e23c847d170d17a62b6855d0bd151be23c8c189b1b18143098b5505c20a721dcc1e71b1a0dac1dc4889899a132c444546d8b2e166c5de426f84c209baa35cce11a0e080462f546983c2221aa33c4c709924b3e038806f0a7930de9a98c2d899230b2444c145111130b6616850d0a0230da616c4c709924b3c61654658b76341a35fc3fb0d7d518e0cb8ce09a47336c2688d22a8c319bc1b58fb0a8bb0b8426484c728ba14e415f86050c26516414d545d898e30ac2648c3328ba0afc5f98d3d157e140c66f945f832e2792901c0e5240551762638c2b099230cc30285fd0cda2fcc2818d50a8b7077417d54598c0a131c26485fd0a720784337945786d614f2636cc6d1a3a085c682545584be0a12a29d0dd28a30d9c1fa535183e24d42a27c369229d51362b1856b0bad512e05b9449823605f2a23c36708ad429e1b390a69dfb3bf479a82011b5151167498d7d04023ab2a21ced91f1a12b47cd54419db23e5425a8f8c9ff3199c7fc543f896612c47c4543d8a6a14dc03c4df79f1637dc1de8f7aa87737cc1e28f74a3ab186c8ea54399f1e3dfc1de8dfaa3c30ffc8f0543780be018c22753d58b4a4f52a1ac05f00c6115a382c5b10c8e1c129e5c52125fd3fbe0f9858b279643e26c6c03b1fdd360e6c18d931b1a0a340efc1df037550ce025804f087150c646f88dd005550be0a089389d6f12a475b525b809e496a602c48b07a60fb47c247a386e61e8c6029420a03f1f847e087e30e421f948008cc30b0e07cc1308625032e443480f820504de501413a84d506a2075c865542d8cfa46ec2f892f6a8570fec970421b8b46086a999c1f305ae3f562d387ea879b0dcc9e68fd5079943fea0490ff12720e04999542986b60cf2a13c2e721415096130862326e9508e2f390aea84318e481245f38d0617cc239541f8c661a6aa0ec63b26d517a604c83b687830f04166439d8bd24e2a1cac39d0a960e528a7c4c9098e14fa819ccc322191fae3f590330bce453a819d0330bc21faa8d5c2d52355506e84c81bca83315f485751c78c6e471aa0bc5e7059924ce32393aa84370b4c67181a91266086aa0ac57d25654c8e13087af0c464c8a812c5a12049434e1fd84930c6a434a832c58320c94bae34192ea8e7717d42f682d70e760b3a7e4c49b1f913d3e2568f4e883342349d442798c5e196c32b827908312b8e242848b15c541ee2d6907a8f0718bc19585a10f053e963178fa4a10f16ac843535d8cfe4d72a09c3af02b60ecaa08c5d50bae03341f7540f9e4e1344772540da0b6486a20cc419281713fc192930ea8134cac80d835d0f991e9628187a4a80f2b8c0cd8b2ea7df0bac9f747838a061e0aa02c20901720812269c1d109a5081ea0284bb017a02dc1035405818202ec10342b5856a1baaa01cb3703362bb2866d0712199500658e819b16bd4ffe17b85dca7fb29048b88b068f1b07cc3c653fb85ae1a62505ca0505aa282a89fc6990d2e154489f5305a60a10729fcc1f525ed4fde31b869aa257034c089912aa21719ec2d2836f0f321ce43f2910b058d4fd623c905117354fce2cc8698a5df4bbc3b9524581aa046c922537984b60bea8ecc63726f1226e1fd849123b113ae3ea87790fae1e4c31686190c0217e4275889b0cb14fc6358868aa5c718042fc92e2a7df446414a8fa6a7db173c2bb413982721b5a8eac62d0afa141c8ea53eb86ce13ca9f4c5a5092a1a4a8a2c62b228a412a5f2c59b0b3a28a25f0cbe117c91d1629585dc8a331d1428c511186ba0cf281ad01d03aa075c32c46ff88ee40d488886970eea17b437f53e78d6212ea841c687208643bc34c87750bc2151484153e5877a39b29f1c14727754f8624693df8c6a41e29eec12121014f6e1ec857d096e1ac434753d985d2370a918c2e921f50bbe1779230a7af0afc322866ea7ab18ac34953d389fe4432373c36920ad087e2f2868e831707740c5821f0375002e373870300154f4603e80a2a79f199c2108616a79b0fec2488faea7974c6c3e74adb89a62b6c86b44dd8b1e4cfc28e84dca793034c35e437186e21e629a9c4c726a54c6e33e931aa6070d4498143198b260c62948c0b32521177e24485dea71318d49c450ff8d0643fa886c587221940fe1b5903e917f062445f4cd58b0e44340cb8cd4a78f16442eb53c58a0630aa52cca4114b20cac51353c3a63e03140bd536b84c64dac67153c182524efe087801f01554ef6087801f01ca02ac0bc536185d24d8219ac64d0b56175c2ea84f504b20cd41f753bb86ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4679454f8a9e03ea4a4c0bd017e02b430886131292312c67c8049010a00dc8208c9101f233d467f815102ae03ba67ac0bd1896252405f8cf9015a324407c8049006e021482086110c26129c680816719e705540774c91992205b468084ab094e33f467f8367251d328e0eb81d903a6328c6794ced816e339e91486c98d9248ea667c34b200d0c7e69292b1063d328e69e8cce863f3494651831f2309337e93186b699af334c6428d329977035435e4b8780962e1a651cd25194632ea625c0bd016e312a669c047008a339a635c0bf18d5334616a8234997b044c894470f8b0e1c3a652c13d1979328e1b091f0993b044c9e44c97898e13242e98fb0990b0a44a2e4c779aa2519469c46cf85ae08d2048c6cf012131b61ae916298cb451c5f74c57822a035c8ca4c2d8dc64f1238bc2170e2d2e1e06e904081bf012406f4abb8992132ca14488783ba089444346578f82195a507c6f70db203d24fdc1d720d127862b6855d02b60ebc8a449d983da19a4a274959815e4f420d5c1cb050206aa123c0bd0e36091a4a4c0b1017a3192373c5650aba428437394690bad1b9e373855d0ae641dc38cc1e1289d1b9e12986050bfa0a7c336882328ed0a7e15f945c8473140c2808bf2846b131c266829f141e334c0d08949041a08d416d86fd0dea08e44fd8c5715022d744d28ca50552065c6678ca3017a05f211cc23519a6283c13d8ca4846b25246698a0f05a21b9c14f8235034a342c6168cf4846b283c168894904720a7c2b2856f0992133426589fb037e51dc62b807700d208d4054802b06762aec3738a0f19a60a7c4fd8c570aca25242b782d1046a132426681bf00ee132c19d823900d202a401581c5098e068438c8cd119be333c66b8ca304fa0aa4023834b017a323484080dd006231da38cc4c7190a283c16889490472132c26684c9053e27ec0df80690aca15bc62b8235015200ac10681a119a61b9c30286110c2617f409e8719170e03bc0b681090be62764a37863b12b242cc0cb87d7136e27343c9902493b3283c16889490472132c26684c9053e27ec0df80690aca15bc62b8235015200ac09e86130bfa181430884c7190a1b9c66981a1041a1c645c380ef02da17cc08486230d161f5c3c989d9032e27844db89cd0c7640924ecc4c70992309c4ec8bb71fde30525c3c949141e0b4411c84cd09920a7c0df806918ae01dc26381a10ada15740ac8155111247c41db8b871a46276238cc4c9099a06fc0e28c5728ee401468281550e3127ee4a48a0f05a21b9c14f8d0b185a33b24a4c4cd098e06846698a0f053e13240e18949199a325c1698c6d23f1252626684c70342334c50786e704f633444fd84c919a625245074c978992133414f81c3098e06846698a0f199a47e464b81971349325e5ae82d314a52aee6698a0f0dce132455d8a95185a344c695827d0656325c0848aaa93f731b44fd42398aca15bc024804d04711c6666f8c9d0e32317268cc5bf20725062685c5650ade131c26494770462094c6578538994b26942638b5d0dce13340d08ca5150133d6689827b19d9337e6688cdf04f651dc6664cd3853e2bfa507ca0f05ea347a657c605098e13242fe94610cd9315e26484cd03ba06fa507ca0f0dce0a7c26484cd09960b949a88d0b19ea315c0df8feb28b201dc669833b006634646578047069604847e340df80721334265808901be00aa62bc5650ade08c4a3b8d1c8e33080403f8718985b1b9c302855d0bfa13fc2b9866d1859296e0f99374941f315c4bf84c714a615942ae8a0f13f6208427f85d714b531b66368a52a8ef132426681e1037d51d60589471a8be028aa31c0b12416517e36693c58dea05f29c7cc8f192e139c64953518aca15bc9c74ca5832e334262bc29f0992315c26484cd053e08340e18cee92930b4c59f81a9141d1b9e3738d51053e517465282f305f21b9c4a48a5b196b33bc9a88d1e94b7131c2648a5b14be14045294ca58aca15bc17c82f3046130ce6528cb4985b30b426384c917e64f14619431f898e132c18f4ca5994a139c66253f9a7f23542a2ec4c9099a47aaa06c4c909960cea691d40d1112348c6c68966a81b12044348d22a7f333bc2738d2ca75b354469284d119c14d16615945f157d47e69d68a8098af2fc40d48afe8dcf47e417984c9053e13340f681bf0aca15bc263823118ae094c37351f985e647d462b934523f24fe468f51f9898e294c8fc8ce0a7f3131c264836920ae174c9a8c2131a0d4d16264829f099a07b40df8cee98af315c3349184a3f327ec636c19712fd315e26484c703da513c29f836b230921b63888208904344349a291b6903f207c410943c853f0a7c62b81ed10da0afca2785650aba0be42ed4c57853e21b44a4c5650aba0be42eb44bfa81a196214fd351053e271c62b945d10da31b48fc84c705f60b4416f84bf28c62d7225fc6230b1619e425f84c704c207cc8db93750e7211d4661910d1292294c4448c1527f22edaa2ecc5710da31b44e3829f098e30bc88687851fb22d9c39391b698db181430982f521420a6a62bc9c726a20a7c6364b878ada15741db8b8719fe336c1008c56a8b307440ea8ccea1431324266945898db0b844368c6d214227ea636c6130c0a0a6c436820d110e095c0f08d0519be31b410080c318b9516612b825303794d4643685650aba) (ReplayFast.packedGroup 6 0xb1442c825f0c4a133c3cf87f312c222cc2c181f519c60b4ca1288190e721cdc3c281971986400439084d504ea4c8c104940506a20474153800d0d791e7e13b83890f3e259c45d85830fa24aca3cfc63105561e7c45b82d326d624cc4aa479f855600ec7de8583002a09dc3cf92b310051c4698a8918870b168c1c2421b83ea086a370c7110dc1219e31291068f1700540fa81f30fed1e164a188b310422062388c50d0a062532387c91907130e24489470984c24542159c2b327350e261c4857d002a20cc451855985ae219a275c47d07be3e321c4c4eb120d0e162c484c1032e0e247dd838521fa1f5c80089490f310e161c2839110da15621c4c5890f0a1e2c3a690550e221f54104838921f913ae3848589002a00ec01e88ef0e1e11ec2c784df10ee21644858833100e138c27f8901112a18ac2d392b505a20b64275887c92930e1c104470f802a20cc40388f90e1e228a49fc62b0cb523d631a848d23b51c26384880691b316ac9e5486783ea3f52384c8d910ce005441987091145219e30d862310cd23be311885891b3241c02d85911181235e2c7887691a300ec01e858f09be21dc27f83c312a121de01d803d23911b3e12f86ce90c341e481593708fdb0f148aa4433821a0a6209bc59309c500b62cc85be802b10cc016806900ce01940358137002a21644898807112a1f5c3e78cc31f5a4214480927722e24f4c47c47bd80863272016c02d086600540338065007600f4034806b10fa23e423d862706b2244c48384e109c63fa42be859909fe156c2b1880710b2225431187d725421e1c168908a8e7f18847ee402d802a21f439f88a3100e00543f684330ca600b480f88588e7f18dc3de873f0d251ef624788d08e7f16944684433802a242c219887d0336228a219c433002a019c032806900d604dc47a87d70f9e330c7d690850e7e2402219c8f911ea1f3c7d687d50ef21ca43de8861002a244c485861b007600f443b84e109be17e42ff855b0b1e18ac43e890110b2241c27b82ab04be412c0d2865b09060a2421d80f9081a10cc477487791ea1f543bc8861121613fc43e92ad10b11ef648988070b16242c30d90c51226201c2c5890b0c3642bc48587bd10ee23e23dec015210a218424787bc90ef00ec01e84ff0a0e137c2c789068f7b1f543bc87d70f260054489890b20c2186c31586590f7a09ec43b4861802a019c032806900d604dc47a87cf1f5a4214034806700ca01ac09b890b002a23d43e78fad27aa218446b8fcf11b1235e485801500d2019c032806b026e23d43e78fad27aa235a47ac913100e162c90d890a90c301a4033806500d604dc00a890b20964f5446e473fa2e213fc403910d10b11bce379902b21c51c360cb8ada8e0321847dd46f3891e4f52376c48f0b4a476a370c507127d12fe30d826b097d1b3e26090b88d5710fc317865a8d530fec8dd45438afa1a3200ac0151fca2462178c1211c59005648c8067002a01ac48584571fae0bc44779099087e240419e88d106563de2176c61b23ad088e2c58a5a812301f4057809127a104de09b807905da23d4241813700f2005417586a9021a088c01d803d20360cec97885f30c02150ca1746a985da04dc03c88d1092e23ba176c13700f2120c17689188a8745c42b0857509c6467c12985428be745c40dc86690531088e328810d08664c7430a92f083331c3488641378092012c24182eb02f5037e062932e81a306648ae86b880ab066c53b40538aca1574a1e85d680a33324007c055063e02dc058894900a6314c61e8c91110e3174624831718a20bfc273800f1882034462180d700a2037c19886ed1a69037e18b8c510816103c62a808586ce04bc227405180a602dc0078c4100aa314c0588c3d1292221c6248c9118ba0c5c62884e700a20c7c17f8049015a132461f8085081e31541b381e9240e31341118c4704d60a0453640d1863e0c5c62882ff01be059c61f8c590826021692987ac801f02dc029894918a6324462e80b1187a221c624831718a2139c02880492406003a028c31f098e132401d893f09a2311a007c00f00722e1c02980b7129202c461e88871892314c6488c5d062e3144273831f240e311c26882f50c0a159426384c9189e2cfc0b680a90d4a1b3c525400f816e014c6218949016230f44438c4918a6324462e831718a2139c024831f0c0a159426384c9240e311c268800f127e05ac8208c4f167e05b408386a519a22c52007c053016e25240588c3d110e31246238181063e314c6488c5d187e035418b8c5109ce0bfc0288055006a01ec00786ab0eaa1bcc0b69215066204ec2488c5880a70c7c187805313c231aa029c0b118de014c0248037010a04f48204053809200dc04290411292221c64884cd098e453402880ad189602ac10686a9062e03440298ce081a3034418f856d0c22184c2648c8b01de32346478c93271e055c0c082ff22e62cfc23881370e010c5e26484cb24f1014e18f86a909a2021405680ab1292012401b9041110e18143088613098e13242fe8b8702da04242f990df157608d40298c8118f231ec5d184e71821014e18f84d1009200dc042904101a2014c02a80ad013a0e0c18b873f0dc203c218bc317063d1aa64a48c911aa104de18f8035098e13240c084d10d5204dc6084c9186d2325a625c085009200dc82086110c26)) (q (ReplayFast.packedGroup 6 0xbae175810d1f4e06e42d99119066e099c054934290a312dc98585bc86e319f41b840cd819a216c18d83f4902700940ce48018502315a3fdc02f006600d40188e1b1abe0eb470c47259222204c3fd87251001204e01780330b16204c4aa8850902743f43ea872112922282392c6230e4a25221cdc57d225a4f821cac02f006600d42c4868d0fae1d5c800839b0aae08241ca881292ab07cc4aa868c9293188c4a44395805e00d41ca4943806600d42c1894292c318fc337495b9ade368c2078d9a92ab4adc1044397805e00d41b7857f07aa0e5a4a8c7df208a2ac24a6cffb25a9228e16c88a2929300cc018934e872b0f7c1ca44d5806600d431284d49287188426a491985024bd23adc1c1038601dc014833a80a718e419585a109220dcc1fd875b078d0036006805292270034652490b801a429a444c00d1111241e006943c9203003492d48f9801a43fa477c00d25a5099e006826691cb003499d48dd801a4bca236c00d08d9235e00692c291a3003494d4145801a0512464c00d1fbd231e00691ae918300347ff4855801a2152429c00d10a522ee006909c86f300341bc48b7801a4102427c00d109d22ce0068ff4805700340154079801a01e2451c1a9114522be50582d905ae2b42451d421208a4e2243ec1c121c2078433948778f72506a436c00d06ce425242cc3831809211e32193ce8d7f168435f43e18afe0f823c5c58b0f151e161418784851b098414643cd89220f323c1c61d0f051bfe24486fe8dc34ac4370433d87aa0cf2107c477041d06660f9819884df188c137473b8b4e1cea421c49b281120fe169941c80730d7401c40df844a037a41dc59917c9154e33e8552906719e497c482f8cf64e62416c62519a9206e31192aa903319f497b4815806a41b21c9c57f0725201e1c683f08013044c0698413001247f22a6c6af1f8209848d4854d058d201647b8479122d200e069811322f51fde43d926b10611fce32184348fa3013c02583ff25111e7e2578ecc8f1707cca0b90ae81a30604068478584260724005418b8b4a123c1fd83730dbe105425783c6802b164446c90a909920fcc6a291dd002a062c76091e28ea714946974731801a3f82395c36322d11c460178cde8cab04745078ffc865b36446d586551b4500263698753014a0024196431585fe0d1418a470f869a00d405f81210d6d1b86097836308ae495c8fb46d5816e02fc6d045238ca2043421a44e98656450a26dc4e909b60f1a267c29922120a7225fc61b0c462a821f8c0b724750f261a683551ec10e26018802f1ab90e1e2bd862f087e471219ec36f0b360f1a15bc1cb05020adc3988100859b085c10a8f0884db376c6e782131bc9083e1ef8ff7090a41c43bd939283d32fa42c381e9221a1d343ea91a917f907a65f4858717fa246c8d4806b83e609840cb86250b0e1f5c3ea87cf198640043908fd91f760814a02826f04ea0b341a881d5023a32ea034c00d00f207a40f5866c80cf052c0b940658b6649dc96b91e906b100f62c7852b252900ee006804b0da900e62148297004e0cf201bc27d241100562c885ab07d2148c2ea4013877a3e02008c3891bf90036107870f10b2005401c803b04da0e1c84c800d002601940088847105a20ec2be8037108618b472184bf1dfd004e01d803d09c24afc26f4011801a004c03480150e1e0e1c84c81bd07120042006c70f070e42640068013007a01a4035853d0a82019c2ad930087133d7410c8f1a80cb1c3c1c3909904da083c00686e100ca00dc4a88501128500de1c3870f001a00da032c8c90a02231a008c3870022019400a80ab1bce004c03480150e1e0e1c84c81bd002201940558859007200ec6e88dc71b5e084c1358ddd05f237821c3c2e90e1d0a363119376806f019401b803d00d6019c1fa90f684db0034483420f841e003446e83df041e201400a820f105e003446e859d11ca162442c86230cf20194035838307e200dc01e806903e208fc12d8d851e4633dc1c8838720a5083e1078015001a20fc2cd8859108e0f543fb85890cf20dbc032806b07060fc401d88950fae11f43ab8787073217040ff820119b21e62107c20f07a60194006801500d2096c035838307e200440558859006e09b411f828d04020e246ab426d8b1a07c4032800d002a01a412d85a906de01ac1c183f110b200e401d8cfb1c463b8c67b826d1f664b743d487d70b8242bc4ad420f801a2054107881a8713005401c8037002600ec6b28d7f1b0a09ac10b82151b050a36006895b0b122164311806500d60e0c1f88037007600f466c8eed1afe0e447ed87cf26ba22ba107c57f10b219e431190af07aa15fc2d4836f00ca01ac006838307e21c3c00880150156216400980690fae1f3c3ae87870b8216f427f828d079231a4192933d261e083c0de8dcc851b0f542bf80150072004c01d8069042e084410a933d19d2346c63e8cd903760a341358d0c870b3dac2688efa854f0b4c95940678c7e1a7a02dd1b7032e3f6476f400d87121c440068859100e01a400a8013037642a402d8591007a11ec48988a31066240447c88c10cf21e2c1c2400d87121c44006885910fa019c00a88431166250c67190bd11a1019e12f82ab0c62005401d803d11f2228c419858f11ae137c169890109fe1caa006c00d0e1e4c5443e400d802a20cc034806704ee) (ReplayFast.packedGroup 6 0x49e06e81269cab0a04002430586c60c12724c12b01c938b60f58c8a859b0b341364dbb85d205da32bc61f0f6a195a68dcdbb1a3538ae1ae833e9c4f07cc8fd4c278982130c6134e238b3251b2710c3d915d9386e0c4918b0a9d38660188e0d823642026ecc35106963d7a108c11b024238aa0ffc1ff042202426e5d449200648a26bbc6c724bd26ae2be85811355358e090907e9abf011c02280411b9535560188035005e358a149c19d22d63762060c2930181346e68d8dff022e3832541c3d915050a4e05e8d548183355406080b91aed09a60188033005e357a0c6c18d052609a20d0c1a11d410f261a383c89c0709f41418f049c0309f462b4df38c96133a6f2c081014922de0ea81c91d2903be07788b699cb132c6724ddd86ce460a6ebc0431bad36b605e8dac9b6736cc6d64dcf985a34d26ddc11b1bc9300e08a8c0302f936ce0608dce8d7701f47fe94710dee08fc8f341a19aea3a8c7248eab1d4e36cc6dd802f022e0d4435d4189831206846ecc4cd0c2d1aee35d807d0d8e48ba6ebc047008a39526d9c0431b65077602681dd00f1314e36692369317262c6294db3808236ca397c1d90e5d0bc666882f09bab02ec05f8d7c9b8b02fc6ec4d1b823a046c0898e4a9a27346c6894db59a12341c30b42a19b6a37746ea8dc51bae0d441504de7817e3cb2645c0491915201e73e8d8b100e3c9a6deceb51d86347c73c8ecf023a232a6c2cd851f220d2c7ba4d8586aa0d1c7c04d579bbe45546c54d559aaa02dc05f8d849aab35d405d8ea4815f35546dd80af1ae9354e6ab8dbd017602d46a94dbd9aee02bc6de4d57816e02fc0588d569bcb048408a8e009bb302c46f94dada27644dc6ec4d55816e02c46aa45c59c4e35846d687ed1c41170e3c385c50a8a170a6f0c4b31e5934662be861b1a31374664b869a876b157c2b883b49acb046c6b24dcf816636f26e6c3471eed371e00f810e9b5f3e442598f9c9b07046c919429182520a440874785822a1e126c0c0b30172354a6bfc01f013903fe06980fe9acb047c0898e4e814b517c0524d5d822a048c7014ccf808e333a072c0e5021d1cbe1ab872e9a67085ca38470f8db21c3a65dc6271fa51d262b9825309ad1b7608d922919761b740018749062134be02180310d5a34ae371844f08161eb2692c0472101348ea038bae91970d344654d1f808e011474c4d1d9e0e072478e4d1b839a076474a4d139d3a072c7594d0d92020dac8614d0b844a07740dd4d058912440c4284d01855e0a1c08c865a905b3e9c92390b100524b1a0ccc26103324d344164005842a0012004c3c5001133fe67f8d011b4e0e2c6cc4d01871a0e3c7b54cff9ece36841c88f8c99fb377c1de8f2899f750e41df83bb1bdd33e624f82ee8cef121c21f8677279916a62c581f10cf20dcc2d48cf90f321dcc3eb8faf0bca43e267cc5f10bc6405a67bc105026533d63d59046905f123c2d2858903e6114434685eb105e1f5a186c379061a00aa679c3fb204e4f32163c1f30b16508c1634ce98c463eaa3f5c1f30fd5337e7ec8fad04c60b548e34cd98b164cca485d0f320cd1d06024890a865f0bfc3a0874722ea0cba0c3c187033933560ec8031023a41a2668c11f0246049470640cb81960d8492046cb8eaa1b2a652c22510c532760698d34932326444cf49db80e64db20c7c18f0aed26464bc8991107e276a634c02118d129ce130826314e5325e31b86330c6a2c02649c4a102ed324625a8e86991f0b4c16b8adc991b12d471d4c8b818a01e263ece331c2e382470f88011c0931ee75a8f43096a3d0226cc4d9238131e66b38d8f04d63602637c0c505f531ae025804d0531312e16b8c4a831f063c0fe8c69803e09a20f0c04d03c201e20c4c189034129e61308a7880b7098402d4c5d939e304c4108b5098ab16742cd85971441314e8c68f8e98a329f416a8a6e989f01c403b825a989b39f474385bb1d1d312e16a89fe940f2a944e381e9168d262e25684ab1f1125be4b782d913150a1631b82848e03098441091b709fe1ce439b867319861c841528700903b281c40e4c49842a4072623ceaf1d2209ac7074c43804e00a41344c4182ea4dec0554c3f80ee01cc2274acd8b4a1a6c9c488a10c6e2c0253cca7904be2b3261ecad504be2a02342c54b0bca1a1422e4c118c464762602c0c302e5206e16b881a97d310fc0294be589761ac434644ed8b4613b25d1c2ab0c62196a1b2c11502f90c1e1b2830706412e1e23880e301ed2b6e05b8c5695770354a3947858f0a488a536c0bb2475214631584890d251a662cd83d910a104ee06b813a8a9f131c313861689a70a94433400b8912212c34b86990eea4452003c1d909a500160e4800b0da2028c00280070a9d296e097923e9417035c20680fc93c30b5c892418b90961da484b832b0315212e24487e710961a624b3c6410a3e189c336484b89121f9c9f98967109616945cc49678fce1f642448479221d25561ad928090971f9c2448699109627843f384890b4a1e044b3484b909612243f388a10f022c62425c4890fce3b144f084890fce22845dd884b12a9278624487e7223a278434c85a51785278624487e7223a1f6423c8ec50d2e1a642f085450d1e2f0a4b3d37f10962bb24aad37f0d3122862cf941e8edb120c177848709122e7a292cfd1246d06ce0d985250ed9))) (q (q (ReplayFast.packedGroup 6 0x3a2c76680e11c660354851817d02561bd49c68e7087af4c5c002879701ea31c46d6883b1db2302c37a86cd01ce3e3471f8f471e6638cc4ac803103aa0f5c840483b81ea31c435d82e510761e444668a0f13fe3782638c449000a28a62dc9182941f27fc75649599d1644e46fc4797a3de030a2fdce3b1e823bd41c2ca0f2891038e00285b91bb9038605e80bf1e55009e6728e1a800b009c07a88cd10d2352c01380f5119a21a40028eed0f2e04bc85186431a9a3f3a013c0050f2e04bc1d883b506c647c422b86431fe900162dc83ed0b7235e43cb840b01ea23341b3812f08ae190c4ac92d501c6038401282fb05ca2d543c893170b7245dc41d81bb033a0014200865c800b04bc22b89590ca619b42fd8627004e02bc00283851cc65112200c0af1936345c68481170801256695883b69107189c299866c8f2f03d40ae46bb82e6109c0bc40f581ea059417d45c58c365062200cc6119961aec63840f5a62e05040a785c5029602bc68d80f51db2369c6fc86bb1e6503d60a580f50b72514c205886907060ec41b184571b0e05ec200879705ca1d6e41d89fe8a4b369c71f8df90a4a39c215bcf471ce20adc78b45258a4a1eb207ac0f50b8b058417d40f581ea112c224814b08161e4417d816905ca053c41d8dad0b8a21a437dced91e0a3cca2e2cd1b0ca60e0c20080cf1b5a00144ff81e11d9913be79a91891aad10065148f35094e3ab2123c17d048e1bd40ea86cd1b2225646f142a19e42397413e8f1c81eb16e4a2882fb05ca20ec0a581611a3605a43c880f507da02b48bb84492306194c20582a1000a13bc3ad42a190760e0c0568643081610e420082a1249e17144ff8f708b8b17147948e5d0da7200c79342a19076346c329851f038200160028dbf03433c0c72e82b71e3903d60a58d870c8619b431385ff0b720fb41c19451015a45dc224918308161e4417d816105ca068c68d84391076220c0d080f513fe1b4a07ac83b02fa1bdc36c80f48343346c1508ff303410a860be86f50dee1bec371909f0542497c6b58c9d1ac103d607a8dbf93fe3c1207acee51e3a03d47144d8782d20bea6bcc0c728a1302ea24817d024238ba369ce131af236fc3698e509453361c72d8ddb1c4a497c60487ac943b28a42478489143928a6524848714511b4e36987ac93ff469411f89fe830b08bc861903d181606146d9802924b93d961a590808da71b94374909f0da6025604a823f12b134ce03e8d329ebf3db47b38f268277020409d4e5784fa09ec72b49ff93fe28e49b48a089d4f3f6c6cb4da59d4e3ef40be4d9f9c2e39e476392171d85365e6e091551af91b266f08eac817702ec3644b219f1e45e479a48af9bf645546d443919ebe37e21c5c38b1f1636941c68f68871f22bc1c78b6505a62c821c7c8af14c50e2e1c78d970716367a1c7c38f07223d92813d1e9217e0a6a812c267260d406e0f191e9217e1a22802c61f1f49400e90589591ae13ffe01890ca9fef40dc2e0457b8af616044de4f719e0a3b626f8cdf11ee13fd60138fcf8cc62532013cfcf004d3f861b58fa299f733eca1d943884db02f46e542379fc209b47f182ef046e0ba498f812b27793f467b6838d1b553b860e881cb1dc136067e88f0c815f36040574f059e0a39c27f7c11b022a38127f6c35106963d8a719c11b024238ca7f4c5b907da3bb26f8c3c51be13f8613692309fbf0d9c1d841bf830e15da0dec1bf0f7206f2136c26d08993f6e6be8ed9071e3b3a136c26d0b72051ca284fd5816202dc6ac4385a34a0e144de4fd1850239aa1c2c3851f3909b67e886690c7e09b42dc8169115a0bec0f5814704b500167568dc11fa6394c0028e9e9fa318fc13681690d3e3f440a7815322fd3f4631f88ad093a16e461f814704b63bb274cce991f9e3f427e9ceb51ca60a0474f4fd18762009e190802725a93f3e3138ffb23ee19b2009c0131f21386e70d925c9ecf16ec7b3426d8b72051ca28826c9f7b1bd437b86cd213e44e41f88d589f6305f4362c6c507e109b6226863f0d0216e4456826d01860ba434f85651f6204c433382bf234205ca7d8c2e9089a18fc4568147187e4de27c4cf891e6d09b6226863f115a051c61f943704da16e4174869f21ee0d8c398937890ab36f46be46138bfa184c30888549b0302f46c04e63822a04847314e739ce639742dd8e6c9f133c0c2738f289b67156c9b94dad9b5a36ca7bbc28305023cea7b5ce671cb209ec7314f61857e0b8c6f94eed89023bb27afd1551b4d3c8e0f290be9e3f362c6d585bb1b4137ce3dc8df294232844714426d84da1132508ce430b7638ea136c63f04da16e461f814714213c1608a8da70d7637e2780c1d5210109b6136812f0b7212741f6844f06d60564776c8691d9b3e3479985bb1f393b0617482fa9d67199c17d4eaba81e3cda508c8ad04b509b631f85b9115a30fc0a3825b093a18fc456826d018612040ae426d893a0ba431f88ad02e604ac227848102e616e41f688691f1a28441368791252d204e70d81e710253a9e6dc86bb1ae53a9606280689d4713f49674ea18c424292747c0c302b90b36294807884db0b341368e8f1e3d3a767f68eac9cab045c72a4e99a5623a4274ac4690901023e1be808e9b8f05e40bb80ab0256371a748c55d0ada0eba1dbc55d0ada0eda747c2191e0103be309861101dd) (ReplayFast.packedGroup 6 0x140a985b9000a000c264885f06d6519c0f084c70aca0ee481f815902b634546778ce1193e321ca3580d0812b1ecc10982171ba5000e0028153000502462af85710765000e002815b000602448518131012a0dac0029205015a126c14a8480815b000c04890a302620bec17290dd012a00140ba80ad0902038e49c8381015502b60018091214604c41b58095240a0a5204ac00326ce0246002815b000a054c05680030cd2038c00280ad02b202541c480910852012c001866908960dac2dc83ed019e078403c81c50a6646fc42a8e16812b02b4001866901c602440568429000a0564213804b000619a4225836b0b720fb406781e100f2357c0e2853303ce46fc7198269015e17ec1ee8094812302b4214842707060cc40488edb1d8e35f43f68dc081230cc40568429000a056421380030cd2112c1b580af0706012c04883a3012b38cc27780950486090412340959aaa039c0be90810dee427c2dd83451bd602546cc4091870611d467d80cf080202440f08079083e079c3fd8e3301ce02bc2fd8699868e4202198c003015a05ac19845bb9d0a48ec6cd441f83aa3472200cf2d095a3cd2198c66905f502b600281530159025637a86f70d9a427c04a42958706346c20582951d5a35f405c81da852b0a5472e8d8b1cfa02dc58a4295817a0a5407e817c852b02f47028e4719ce35ba07ec6f50dc61eb407e8c7101ae356a056c0ad0005068637a86f70dc6427c0d0925f18e236da0d0cd690f5a35ba056c669000a056468d815b0b72102c3c880ad07da0a541ef8330815b19a468d86630896190c32984ff08ea10ec205838306620e9c1d181a1080205d40568483083e204c271857b0d31068668d836b018e1d040f081e701ea068405e8c7d02fa1bd437b86e3213e1eb4723923b1add0cc6060829503b605f437a86f70dc6427c1978e0518e235a2197c7ad1c8e29b46b74295818239b47678b151d0d076e70b8d7d1cf2282c72940f59c2e3ad47298e931fa609ac97a40ad815e355c6d28d968007000c46e800502b602b40018295000a109c0ac8b210b763a72056c00502b600140a980c11811000e22480050b7202b4213842900063a741f685b91d3a252c1c183a301ea3afc6be8edd1db63b1c7618dc1078a0cbc6bb40f581ea3a7202cc0470d6e016439e875503b5000e2dc8c0b00060fb2048cd9b22aa37ba001c5b908920014605894b070602b42148427000635e4277400382b20e8c6aa84290896000c6d58e431f023db408d8047068a3f1c0e2824104861d040488dfc80070e9c1d18cbb02b20e0c0a9800283b70bfc8ba8330800735542148003023638cc7048c891ad238dc71c884707e20bfc45f86c71c3a1d1c981400383ae10a47f680bd089634947f68e851b363d8c1f886d30d8e011400180e70e8e3c343a0930303b63bc2605c0ad084e2c84214800502b2056c2ddcd851422046c01880c1181616ec61ec4ad1e59302e2568f908b77075c2dd8d251ee902b60028153000a05642258449081630f472985b91d3a252c6328d751cea382c3d686e5213e02b4605923a98cb39e46be80b9071235f470b8edd0f5a044c0eb86e50dd234bc667909f06a23b1c91d92851d8530f62dc8c65187a02b60569450987b00140ac85b9089231944a58c3c98e31bd437b86e3213e458407e4c65981202f46f34c3d881630f46b78b151ae530f661e840b162a04540be86f50dc61eb47044c3d8b72391c7f78fb118170e0c1f64c099d3a102c6268e73162b0454539c0d71b9d283e84f83f094171eb4604923a93ff1bd437b86e3213e27fc1f88e450f5a381a4ffcd711ada1b1606b8d3488a318cc228460f8d8a3ff20c7c60f031d25664448d4a91f30c7c1879183076e0fb21eec3dd210123be37a86e31c7e1eb4738429d84ce0a7246ec5b928a522264448868919b126c47c46bf8cfa1afa178c11b05e1231e33e9308907729cc61e47978246282a3adc57d208d1cb61aa8dd881ff044c07f47118236357237dc1e5033909e62fa827889b7168426d46d3816e1c42284c68311b9139e32688ee8573402428785091629061637b86f9213e1cb40498c79057104f6463801b258d009e2738c64800b00140988027029623340aa81852146115c1b3836302790616013800502aa052c46684490cc219a4333936f030a0bcc39880c70d75061663b8ecd129a0ed4434413d87623bb207ac5b91af1009e0028131004e428c22b91ff06860d9c5088e9d0062046c76684b31bc236bc7ba80bd03ae3492013c005004e012422486690e62029c0638ecd1d3a4cb436491a5047e3782013c02701ea0012013c027000a04c40ae813d2146115c1b183b102823fa209ec15d004e033c00284490cd23b340a088050e61009e002802701eb053c17986ba804f0014098836708ae199c334866102ba050401380f526b605ec62d810d030a02bc7ac8da71c7e3b64799813d1bf106161608869070613bc43481850eb503d61798004804f05740b1802701e904f608d8d32804f16e41f6838322ee05740b48423083e127c0b1813d02820014098836708ae199c3348661057e06143ad8d091c52397479480270da51b2651b847914590f5e8f083ec81eb02bc37d40e382d60bea070ceb51c2e04746cf4005800a055407183d701ea233420580e1262e0bec17282e10eb61b22070ced91c7e)) (q (ReplayFast.packedGroup 6 0x190c5f38aa3138a2d1495e805a831b1d141f985dd0b22176c2b49413060e0c843c88ce4827b000c09e8b7b13822d0423e882f173104f65af8abd13c62e3409e8bbf091e06820c2c18500062a7c4e08bf51682188c2c591d90ab22be44128a32830b000c5fb400b80160fb40c681e107e6190c22483ef00de031c0c2843b01ce08cc14689a7135a11f488b86b11f710a362c5855904d211f44179117172a2a2c035c7d700d640ca134cb771426188440791d915ad08ce5958b25167a123c75041e180164eec0c6800b07da0fcc321844900de06144e2867b0c862f9c5bf8aa3173a2d1426092bd032e09842d2836f091e07cc82a910b1dbe0b4475941a18b4a16340f991b72216424c2f58ef8831b002c1f683f30c8611241f7806f140e061601e862708f642fc86a413d8f2204f2005c3cf0896190c224800b07d64d7c04340eb8a564a2c48340878b22351421d808701d606349e385730b2a061459d81a1234a25dc40d8982834333643648a1d08a2290a0c2c4790309063627f852b120e20140c2892b10ba1c3440641858912057c0c6877b0bca178486640eb9a8a19d40758573168a061415282bf0e62224c4ab883f10910616329866d0c4e1c9c488891517ce2fbc55189c5203e2282075c917120d021e2c8808705a20bec33482bf0e6215cc452884d05a6225a043c08701d619b448e873081d7189c503408789fe14dc2958907103e42b443788211149002e9af8087079e000c21d8bf701d60afc0058c51027a188c0c2818d88f24fc40af418596a20b54586415f891211e425b413d96be0b5458e400b8876000c1e7808717ee03ac17982c117ea112c3a083cf087634840058593252a42fc7fc884702f5002e4eb800b0c46188455a40eb8c8619b417d86190c4e0b445fa89d7001742bc3e787d91f5a1acc0ed800b096e123c5d640878896190c00186630cd2068407581e709b2470485f819d23d2061c3a085930a3e4bac012813d17d64b542b8836d0ad2021c0ae854f04660bec09a83f905a22fdc3c8863302be43bc5578b51148a29e495392b282bf2d7c9d389e30596306a09bcb5f05ae2972075c1a10cd2198c321800305f603ac9af83a5026e4694a2284a7190625340ae81691df904de6d38efb1e6608044e040eb8cc604dc168866309fe190c224800302be0ffc1eb84230d061d84975918307ea03ac0c68db31d45057e0c2815f03b711e45ec41a18cd2198c27f83830896190c224800308ea0e9c1cf83a302a605640ad847f1aaa0bec168815f1106147c18c84e30e8242fc8f48187015e0cec6af82e50b6e06842bb8cab18ea318c65b8cb3195a329c45b811d068a31220d0cbeb0b6e15dc0d0860d1c6644cc6da8ca118c2349c1a2841f0da5068652f8abf18722d844f2858b0519057e0af818513ae1a343e78fad00163174557418596be30a455e882113c5057e55f8c2b16c220844f240fd9b423b3c71d8f410caa3bd2070c0491d4902b61be80aa80f70f7c1ec8b7080cf15f42ac40279a360ada001c003015a0be40138067229216e406f807b084e059c24d848110d239c476c8f471d163c5c36a880080f702b4013806700060bd403d821102ed01ee00182f526fa4b5417c91490b72037c6378049084204ac214815f02ba120495d8143060a02ac6aa88c106860dac03d83e5057101ee78981e1039a3e42033c027015a000c17a840b18b61aec0a0814f02a6052c0d7842710d237e47be8f8d077a1492013c00305ea019c98b82f918de02b42dc80df00f601dc1ae836b06c6096c9c18e23000606841c182f908164d7c134842701fa056c0aa80271a360f9414a80e081fb0e0c1d881591a3606146ea83d918fa076ca2486f501fa1d3c73592391cd109a600182f505f208ec9be902d25aa06bc23a815b1aaa09a46ea82b9857235f470b8d131b790ae6719817d095a390437c8f491efe33547cf42699e823d4c7c780d11e2609ec33a8b2280f702b4033807b02ce08460a981afa88606bc76784a71f1d06be25284b31db501ee00180ad05f20bd4033807b084e109421185b90006037c6eb82f926be0124205821102b605540618d1b0452230427e844b1fc2361401393a107ca09a494f817f052a385c7638e9f1fa63b7401881ae852b05f425988ee84d3346c07a8ee109661fec84040279f1a3dd478980271f21084600182f90706084409781591c5a115c1da8e98842316e406f840b1a3606146ea8c7d03b6512437a86f70dc6427c19741859d9e27fc36a817c80f716e406f8c6f00920e0c9be8177085604ac214810d118238b464580c30156078c03d81c509f6361422b92d50ca6220c13481e1030a38cc75a811d1c2d06161f28269030a347c75a8ebd1d3e3b7413d82b8830b05f425681851e9107867ba8ecf0422011c36a90808343053c0a983b080cf078421184270706000c17a82f9015a102c03381731a36053c0a98d53034205f476790891d4d09062be903b0a8507860f08240848f1924350424180060bd40bd41e1815a000c17a8429070605e40a7815319f63a9c45784a7072103462be927d0a8502b62dc93eb00050166025810902d6214a002d4130901000e002800300b2054c028840b193e332458a8c9880b3000c0568c77000a16e418f80352562102c636815907da0e0c6838d511992321c69680bd19463fb408d8058815b) (ReplayFast.packedGroup 6 0x3c0c10c8dde8eab1d546d14a798c8649ec21a4a77983e121c5e24a6da34e24e41869363270920367388f171e8e3ccc4068df894cb00d40198eee8f97380c72b8e608d2f18ac31b86968e2318b458d41198e22046234bc633162d0efe6f883bb077e37b2306c0c71fe1149e08682e102f504666b287cb023237fa178c60d085d04761788cd10239070e0e181c1004201bc055444b82461a5a056c0ad07650476758811d02423842224c44b089201e2166c5270599292e283850d1495297e5418a86837f47040f38593037d290e098844e946742145f54a21a052152c67a48558c2a0fe419586390eca40a442a4a1d943a2dac1ef8ba6943b0f645c24a1783e619fc9744a0b887e2e8a4ffc3d90ced0bb67d282ed0f82152c9da49e1a8163e924eccf13253a3c324ebcfc5210906660cc8820937f13fc8b88ae884ab0b5c12a93a8932b08fc068455387f612142a9456f8c3e2e8a1f3c34707cd14c62b789c68637189c298831a9307292460c81a916250e961fd83a48c7b18e431e8b1a92ef162c4e7494b8c364dc2495c61b1586188c61d419985a20662134c4c304d114a6855830481cb05ec0728178836306c42948bb0825304a48d048f98c5618d45a548ef8432441227ad0b109e92376538819b158123165fc819b15f922fe0cd8994916f500c5e148afa7aa228e815911e914318ac99348838c4e19aa32bc2610cad21be174909890ab4c14a1046098c1219ba429c37320424f32425c52b007a1bec33944db8656136a423c25320ee3e9c0dc8955045d2096170864f204d207e2d782532469206e85990af0b1626f2409c5071a31203e8cb822e830b0b5c0c287ae859f27847e182ce901b02cc72a48018ac215a42ea47fb8c1219b23f6c5ff0c0e19b214ecc6b05391ac67378ed51d123d5c7a1827d0d611f2e3888d651c211efe9d18bf88f672e6c21f8b908d8f1b1c5b9469d80ea1a723a3cb43087e2ce20edc1db17e914be3a3852e8f3f324473c47559afa12d46d04747931612a2297c98b1da914b6297852d00f11cbe03f80811ab11c9e73c84ab1d191c5e0408716811f07ec047471d922e1c3623e88c48dcf084c0e4871c8cbf199432f861689533b6c2548ece8d8f10fc5be46bb8d06119c04585768d6339bc56d8da28d43050425043c18c4609841e0469d80da0fd234bc1190d2d000600090808d2f049472546858242045472f46639f2a39c42078f7c8c9b02fc62b4097a526025a167c2d7059d18761bd83ec819b03341f645fb992e1a4a127c07b049d17963118aa4899f191426745df83720a622ddc34b1edd029605880a48adf08fc51c45439b1a2ff2299c1250e5d149608b8e4e89fb325c34b44fb8c42188c54d44a5973a129451b44ef8b164e5a26ccc97094512965e88afd11462fba251c693210a16942d38a2089330af415d807888a3186c88044398c561efc32c44278c3a1962212cd4b1a8612c466443a58b3233c4231435d86ba0e92210c14108e1107e5e9843f17f50ee61c89440865f0cbc1dc42c79f821abc16343d78bfe181c33543a5874a0f5c25584ad1f050e967688ed709523b2a1aec3a506b910061f583e900f10f7603a915a87af3e2c25a8f9287733b647ca84ab1f350ed67ab84b11d790e46a1f8ed5095e3b3a1aec3910f3e3b4a197c32f06b90e9625184a7094a3b221c8c4b109663e121c4c0b11bc90df682785de86db12c4797435d9db612c47cb433190961dd423140eb8a6a03aa197c4a3094e3b5218cc19b17ed0c362b085690bb50c1653290bb16cd033e1f580ce859718ac5d542b985c642646f9945b05310ade3269086849f2e3c1e98bc0846b285c6478b28846746dc7e1911c8313162c0f983c0827b02f405b8d8882130484718408786ce4a0202cc36b06ce1772028c3631fbd003617082bb05f5002e30f8aa2800b002c2b6942f02124f6422486430896002c2fe855d0ada47c408480050dce1594205800d084e014402c8869282233ac65f8c950cd2300c1408d0e80b347c42b6855d28260edc2f4813d079e05540a780ef010e0bd49a0400d8892002c8f885650c22157422586432866093c489800d0bae176c11989d9121a0c5c17d8059087100162408005079e0fac04382f910b619b209ec09b076d0426084800b0ada50ba084c00b02120be46574109a62e002c2648003046a2fac319859f0212205c4ae8ba1125d04260058643089247c42b6855d122604242138189282604f20c4c60b1af223e48c181590c25042600586110c86131c30585fd0312000c084848110d2336c6a38489224e304a084c00b122611248f8856d0ade15742669413230635e4084429589321a7212ad09324e9093e17a92cd1175042604781750096108421481090619002e98b800a804f093c12a807880170a54005844b0892194c20582f905ea096445d92cd03ba012c9a0849b0296054c4028026852b002c225844900062fdc5fa8b41121223045198cd913810a3634686850d15078623c81e084d319ec319905d210908ce2c883eb013643dc2ed41e1a09e1a2c3e790711f5a1f2a0c6d0cd0ef5002e98b800a830b3f0c4f0405b84464e5c9ba400b801606143a28a070bba19a417d82d10892190c331818d0a421d1402d81e10466269c4c08ce9137d08ce2c581f319b21fac134859f08fa509454e41e1964a29dc6748b3e80b7))))) (q (q (q (ReplayFast.packedGroup 6 0xcca01ccead1b160794772803300de01dc03988b31e0606040f68f37038a3c8401c8ddf035a39740b68f3509563cbc38186e902362d54714470386a20d2c793872b1e511ba605b8f03008a42020d6c1c500de01dc03988b303da07947728f03030200cc7568d8b1e4200e46ef80b71e6e045414181ad1e5e448437481010f0a10362068e7d09cb059c79a41ad822a3c846c580b703da3cdc037807700e622cc78181e5038a06b4714886302f906b67728033008a34243708f2706a2401c3748785029639f203ecd8b00fe02dc91781591e6500e605b8f03008a3cdc03e8219244a1b4438191a3035a09dc14184e51f12397401c8f2f02464e42361c4a71e65024e361809286db0db47994889894e3cd2443c3672892218e69586f4869b0d4c1a3834d10bf3cbc7948f27084642c2423cc8d1c7920be0e581cd1e95208e6d48d7d0956368a3f5c4fb0d1d1e3e0f886be8b6b16d434f478581ae0a0c07d4769842e51d239ac4811f191c66014924a8a17374c1408db686530ca42859132840b162c33692b70409153e2a7862709c23c8c97e45498c721522360c2d70341116e2d084c306e619fc2c581f31c4e285c36087cf08b643e22f9c10d119a4cac42186010be64fba388c59710251c3e30d862b26490b7e16c863726510af623c9042836706cc83b82df108e100415e83b68a930cac261867f07f60dcc3da878f0d821d6447785488c9b1dd4359876923e612e425b864d20f91aee2be889a8d73188c89188948cdb162c857450d8b36415211cc66d047229542868a568cdb293c5258a4c8cbf098c4f5465d8c020a6a32cc32b031519569b489ac8c7b18c48894617857e19ca309c59d13290c6618c8bf28113022494344db8c72136a007c00f232118460078b168c17003c55f41bf801e06fa094c00f02511826007865e8c0b003c35d418f801e063a2fec00f234117a60078ca48bcf003c4a645d5801e218a2bbc00f243115b600791e28ad7003c32e4565801e45ba2aec00f1ff513460078576899b003c30b44cb8afa4e72264d1ab15d509062cc8240898f17849b844918ac615ac2ea437f804600a41bf884e884b4bbc9e643b784a6208a18ccaf906322d021d2c4bf26e10df63158658869f1804304431f89260e9212ac5a704a90c5e23c837c833f01d40cf430f817a1e1214fc62b0e2109e631a863c8017186c00541b18b6606c2125c5e704f1079e3188d0083a331ac812419f80ee34320c5c49119e503be23e882e810f162c3f5408583a22aea020c6390315003e020831f061e131c26484cd010e0184026804f1652003c6198cc51282067c61b400f810e021402080871652017c031800f08ae2d2a043c00f00820c7c18781e7010e3a441b39205001e021c18f830f0bd2079c74883670082115c095891301dd079e0078424810f003c4ac40858032005c02084c711ae243c28188fc801f0564042800f240e056c6648d1519c2321c32a8c5e810b0be4007c159010a003c0ad804109a2439404340858082003c1b590e5229d003e2b2855d001e175c042400f80821594263855d099214e42ed831702b6003c02084c9098e14e439a85650aba176ca2781e7038a1c642dc831f006a0d3c6698d0728d6092a042c04126a6010426384c917c501060208887000a02142654041910e01042658367000a50dc227812b053e0c7c18783b7029e17a4077429f910e0014020943711120a7a265c29f0082221c18f830f1d220014a1b8888853f352c020c1590081021e30286110c16131c2fe82928083221c002829f0c0a17f433680412756132a020c29f0c0a17f43368887008200148fa815b02a60d9c2b686110c26021c95d881d19ba33046888c810caa3162043c08708fe1282265c4c7099230fca2b4041853e18142fe866d110e132c0a9804089971594263855d0992481c0f385db28ad010614f888710be132426580052222010435c46138c0a182c22794370256184a35cc31f199234e46708c87193e34540e8870f0d71217e443836b0aca15742ed885f0cd30014227429f82a60a7a268c31f061e131c59e429f910e0a7c1b3800514850a7e44386691a7a132426580052222335c0ad829f13a624a418f8035199234e46438c9f18be046c465429f910e19a42b2855d0baa0c7c26384c918ee33846a884d118460a7c9fc488791e2466a020c041110e334a478c42502b223c25a5cd49096234fa478c4251a7a0a7c8c287350c0a131c26485fd02b60bcc17c866b11e2415c2dc8cef008a341c5a5800f063e00d4a06834f196a4072007c00f195202e4622434f869e0c7a020c0470082319a4e9c6050c1601344438c850c251cd663f8c72862b1adc39e83148a531cd429489d29697073c0e48ccc967b4eb4a3589bc9653018c030914e964716bc81e44d789ae4d92590cd951dd6080479043e7877a0f9a58dcf53096a3d5a58bc5c927d92a7612b840084fb3dac13e8a9c918b23145a2479f8f3e3a2258acf0b1eee399a43bc07500ee0b1215dc2e30576192c43b4ac3875224321a7c345069e34a2342c029063914961aa83531b99112e22586850a4a3ac2560c003046d21de43b82a2957f061c81881a2956b04140b947118c621c42557c1d103b23bfa54ec2831e0d2a6e2478489175d27464e8823f148d2a1e4c989a112f6086c4ee4a839896282204ac0951e42) (q (ReplayFast.packedGroup 6 0x4b040dc8fa70b6607e40fd833709ce099c085911880af026404740399b8200e46f1804d1ba6012c6db82f305f237a41878032807301340258db70a16015c03e80cb007236c2065c07d00ae0134025850b1ba6072c6db8117019605246e08db9056a1b1203ec01b00c201f40ce8dc88197370402b804d0096142c6db8fd5180501f602b804b1b6e045c1358db102aa052c0ac8dc11ab236e46fc872f0d8a1bc43728477141d015e0278def009636dc2078df500c6017c8b34039a25603fa01bd0dd000a051a019cead01ba377c0198f2f006e00e473e403781ba377c03e8f2d1d5a015c6c580b7006e427c0198f2f0276397408a80d707e20e0c4aa8f29185a483a03ec0331e5e12d4756405781ba377c8a480331e5e3ab425a8f2d0752032a01cc167024900de09d8e5d1d5a1b9401b80390f5a1b1403e8e2880731b9401c8f210276397402b82831e0600dc0198f2f1d5a03746ef8d09081e3ca4061822b045a040425a8f2c820315944aa405780663cbc756813b1cba045406e8ddf00ae1034080403980663cbc09d8e5d01ba377c756816502e239f43cb8f34806f3ab46c580b70dee04ec0a640339d5a00cc796813b1cba045401b86f7017e05f201bcead00663784799803702ae00dc84f80dd1bbe3ab40198f2d095a3cd40b88f2102ce39f405f813b1cba34244038e01007100de36c80dd1bbe3ab40198f2d095a3cd40b38e7d245238a2019cead0276397408a80dd1bbe00cc3a0812f026238a478e81611e4200dc37286d922d9058671480dd1bbe3ab40b281711cfa3cd42538f3302c225541c183a919da362a0b0c0dd1bbe031c09d8e5d00663ca420987ad197a1bac13587071dca47a40ce8f03004205fc8ac81aa82773ab406e8ddf02da3cd40b080dd1bbe3ab40b68f35006604ac3a08c3c81bb037473e8ead027605a40f28f348277037473e813b1cba058c79a8ead03cb054c361413b9d5a045409d80dd1cfa02c40be86f7213e0bec0a5813102a6053c71488871e66362c9308f2c830330b43d6413b81ba39f4756815306d9037675681811cba045409a809f02ea037405881e505d205f425086f508b21bbc09d41e58302397475681150162102c539418196aa060206ec181026a027c0b980dd05f5060675680b11c52360c0c041ad8cd2115a0c0ce2924523ab20b0c4ab1e5d037606e91f6829b0d9472e4057822a44f201cc6e11e3900ce01c934b006500e601c8f2f00ae39f40b48ead024b12ac79a403980ae39f401c814f1b1500e601c8033187e10a472e8117007230fc2118f35085239742058ead095a3cb405b806f00ee3ff49468c7080af015c039c07300ee115c0028c3e80af015c1c18033038a3cbc0928ead0302362c0b0814c8303183c756416187060ea41d681571e5a3c9c71480bf1e4a1b720a6cead019712c4799405780de01dc02b8f351d5a12b4065405780ae05346c58ead007207144aa816d1e5a39741a6925880af3ab40a68d8b016e00bc0198121038a039c8408ddf1d5a01bc03b8ffd07121bdc84f83ef00ae0fc20a6c15b1d5a01dc486828e80af0f4479640399d5a3ca40238033038a048402b8d8b005e02dc01c86991e5900e603b806100de01cc0e280331e5200e402b8d8b016e00bc02383f7029a3cdc296816106920d14797930d1e4d058605b802f27b905360198121008e07147b240cb87de3cb202bc15b1e6600e403b890d1bc100e601c80571d5a3ccc25384b11bc23cd49138f2e80af00e47998f291d5a222401982a507063ccc72e81171d5a015c73e80cb1bbe05c417d40cb9cba0714058814d0d8a1b946f0909f102a0fc479380cb1b15053672e840b081e30fc79740579d5a397401982a5038a01cc03b836d00ae3cd40b381691bbe0a840588d631806194c205845480af1b0c75640399d5a00e46c5802f07063ca40238033038a048405b80571e5a0e8c79383450da639f40a68e0d1c51015e7948047068e1b4c8c98e7d0d9a015c91b84ad09ca377a02bcf2919fa0eec272403987063ca401983a9075a3cb47938ead024202fc0e28814806701cc03780771e3a22cc0f281ed1e063b9479b81811d5a00e402b81611e5a06b4794803307060a3c1d68f271d560bfc189874b0e861c1c3a79173242a08340618cfc80673cb40f6805703ca3b94037807700e622cc7818033051f37847994033838a054473e80330236055c7144033817e00cc02286ad0d9a487c8a48dde835b3c7403b8ead02c23cb425684b51e6a3cbc2118a4282c33c740f6803900ae3ab40f28ee5006601bc03b807311663c0c02281c501963c9c755890d23062b0c1c183ab0b724f1c79987530b5e030c6ef80b102c249e43e982fd062612c439e8f2f0d6e10a408a8e5c82c33cdc7948f8905fe14543ca831280fb052473e40579e6e0d541a88f2d01963c9a01ccf1d1d5a01bc03b807311663c0c02281ed1e6e362c01c805700fa3cd40b781691cba39f40b0835706a20d2c42f4161838a01bc03b92590da64a34796407d9e3a3ab40f68f3709563cbc03e835106963c9c794830303da0794039807708ae199c92e407d838a3c740f6806f00ee01cc4598f03008a079477280331d5a362c05b80392102015e7568d0900ae0454091811b1cba3cbc714816f02c20a3c0b580dd0dc23cd473e8127052e377c793840b1e523e2403e83c50d96) (ReplayFast.packedGroup 6 0x4e027804b0cc500260098009009a257c00c801700360074a1885a500c10136026859b00c30ca4147801300c2120c0248039009e423c6e2811502fa1bd436686e3014a073417082e501b20a0419b82f70066085494880a3109a20ac04187c481b304540be86f50dc6315c60180fb112e21cc413863501b20b3a052c283230e4892026c01300c2120c0248039009e013402588eb0b32227c0759341026a029443d8c6b10ae0a9415f88e10c3e451427f850725ca236a052c2d50f8a399c75e81f7022a0292075c89f05c20b9443d883111d215f4153885680c3017402780170092012c67d88eb113e4b3462082e105ca04d43fb401380120134382801300c203ac7f182ef11b620c443d81a905d23c2a075c8df0026127c11b804f009623541748b1b20c501860048013009e012401c82e90399004e382804f0092018403180eb0226194c2a08013108220f428380391f023e441de88308027018438280630226194c2a080130c36012408581c700720864147410b85a21c1400d804b129e22c42d182d3111a31ac98c82bb05de33e4497825d0906248c08588de822703ac382804b00c2044c5f988b110820b4c7b0888c8227004c07582d10226211431f883121f6120c382883d26b649a441a818b106d044e0758013045607d4169859d0afa0b44382935b0226254c470888f124a0c4c17789310906062a089c2d126b61c1402580610c7e49a41178347069a130c1738f6102250d36382804b00c23d8444543478e0a012c0308f6111090b9e33c847910a508be382804b00c23d84440422b85a21c1459f88b521f6120c44f849d26b622a40c588a68027004c47441c78e0a071c28388da838f0b4402680490021004e45c80eb0e0a012c03080131092258c1698f611125004e48487051206018403186530a82013c0248507002600e2075c2d10e0a013c03080630b6a192431f854101d625744ab88e9124e08ac4b140eb80c21c1403182d10b6a18fc2a08649009e0124026822f047603ac0e388b1167e22d4453822b8a0e21c20e3c2d10092013411786a3090616d431f86490c5208ec3dc8705038e254c4928313031624c20e3c22b0b42071a115c88b051e0a0c19441c78c360b44409888d102e098c22d8313125d03ae46f88db0e222382004c0eb05ce002405a880b0c9608ac089c87b10620b4c44f40b591d602d41818830816b0b5c44f400981d60b9c004927f1b86017c03188d511c2115421f8f5680130b9c47580eb1ea6013c7a68049007202d40268f0b0096399c1a682e70b7200fc00d806106ca470c9b78e350062044c00483e7038e06747754009809e3d340258e67068e012401c80b500123d6c1b686d122723a0c23e86ff1eb211a44968ce910b90db60258e670db649921b2c6b51dd6013478581c7009e3d3402480390096399c1b2936f1c690d961a380b50f790d3617388e8868b0b5c45c42e7851e012401c804f01d6073410c82e706062122194c0490072013c025832885cf03ac1734329a7ca39aa173c28f009200e402781cd043233ec24182e7060620d41898837268220ac1b983fb0ff204d423187770eea424c3ec878a85cf49fc14780490072013c0e6821906060c4c17f884d0ff2162c50641cd9ea60ef47a640eb81d6013c0248483039903ae07582e912390a3e0248039009e013478683bd1e2503ae075804900720b44026804b00c2018c4698ec50fca1f843c982e706520d141b2894706da0ef47368f130502224c147853f069a255a1b6c04f009a012c6c087a511260a3c4ab43658d5e186c40d434d8a061e941de8f90868b03ac17382d11d8a1f84357834486530b4476287e10d5e1f8c3bc85a5009200e4027833706520d164b190b312890ca631583290c360d3421c4329809e01344a38427098a13fc27c895685cf0b4476287e50f2603ac1a2896306520b9c1b2432985a2470c4ab83290b1e0a9480787f5009e012401c803f009641dc42480a1211e398c8404345a38603ac1a2895305c22cfc0cd888a868b0b4476287e50f260d14024803901420b44027804b06da13fc4a8913307860ef47368c03211d0db617a85dc86cb16940248039009e10e419b834d89fe4ffa1a2c2d10b1e169483b87f9010e20aa19bcf41077a3cfa075c04f009203ac0e6ccfb11a503ae34881cd01d6126c40288d3122e1a44075849b11ee41442c5880881d7128423f80ea839b245c386869105a2013c46c801d00c60c7423d81cc8667421476288da839b2474481906511f903ae02f805d00360074031859106f64edc1d785ff0c0e113c075925d0df619c20c5c32b0c7216841b9803f08f21e8c9e6818b0ee61dd4220843d0eba1e4c3ec83c70fbe435c1ec83db039a1fbc28d431382824d02187c8a9110a49ac41b4303809a012499b422d828208b217fc93d11520b5c41b42b5856a247217ec26104a90b9e30d8916856b22940cd887e85431f4422b4297921e10fc479428f809e0134133c5ab254508b6170934084574c542d687050092018412982e7207907ee7e6868c83f3166c82441e5890e3eba0d5c63b09d905fe16b8faa82c30efc6fb414da75e1a2a0a4c2610cbd04ee23c8552824b46a482d856e822f166c1b783d50795042e0fa85488203165c1ec931b086d03fe0198fbf1d2503760ea81d90b7d032e58d8ebc811f1064857407d8ca2))) (q (q (ReplayFast.packedGroup 6 0x228c99340bf822a02fa140cf090f9639941408f38857b190c002866e85770d9c095844e81af02f478040bf81ae010c05f919c817702ec8b242b783ae02f43de42b586ce113a150c5a5091e0f2a030c57f092e18d400e8ab10fca1e1c26581d706de166c3ae83cb01660f1c19380470eae0e5c3f086af08fa018439f839308820c5214bc7d70fca131c83c41ff86de166c2bf87570eba1e1c3cc83990ffa07fc0fc429583f21e9c147c67d06e61432146c37506ee1a9a141c61b087e122c852422d88f20a320f6c5f924e106de2f6845c807707b401d41b18aba03da033c067170206c498b8b728363019c5c08b69045616e41f683d909163e3c24e819d90d21cd20c6c61b1135019e0ce8b7d150a18ac0338a13045616640c6812503620a3c5bc84c3164a2da49f483730fca472c4d341b1845616645b9849316fe15f4936418d80ce284c172819d16fa08ac0a08b2503362da456b818d16e608b4558419d845616645bf857d033a11d44348a850c4623d49968b72833b2dfc0ce8b790c6606c43118a8483632dfc115939510c106765bf822b033a13fc28f8b7721ae1f5c3c3875b16d106765bf8067142608ac8b88ad7033a2ddc31090d905aa2c920cec067142616cc32084f7036e45c40d8819d06b108b63f086af24de2dfa033cb250456019c5bf422b96f608b45bf822b16f20a5409293d9170212241414295852a2dcc1158b7916f608b45bf93d917021234141429596f608b45bf822b16f20a545c08b69091e0a0e84287e10d5e2a1444a89a6845b2dfc5be861b04562de45bd822d17020a0c5b9848d210a1f84357866d134d0a0e1158b790b3e2dfc30d862d05060494434848910a23ed43f086af05190a0e1158b2503362b5c0a08842845b4d84174848110d249fc22686c71f2908ae5bd822b16fa0a0c5c0862b045a2a141478a13272a0614592428f83662b5c0cd8b24850b03ec1db4283a50608b61168933170108b61158b7d16fe2dcc54286c7134e187c2c5889511ea1f542d3877914263e942b784ff22e22b5a115cb7f11b2490c23d8b77164a2a142c188c3235201ac4d3421583e60812092cbdd167608545ef812515e64c545ec822b17b64c5c4378653089a4e945e48bd717ba0a0c30d8483045a2e4c3c1832b214a2f545ba93ab1ef217e48c0912e85074e94681822d97ba186c5e48bd920d62e4a115c22b17be085459d422b953215f47f28a2d137608fc44a86af0f5208aa092cb3b024a08545ef412597ba2a64092822d145a1ebc84987db137622545ee422d8c463f945ed8631055615343e0865b1fae4e92092ca9905a628b47f28fd717b64e941428124842b2f7410a8a2d051e156210ac22d17ba0a3c14182150c662f5a147cbdd050b162c4dd421597ba08543118a98842b4c8410a91da85074c840d98bc9153208be31188f4845b2f745798c11153108ae0fc8b92842b123c5c9413d827a3aa405c8d7a83ef0d4c1ab8f72839b096406c41c78b4e4fea03ec4790c360bb2004c00900f906ce00482ea831b00242f9418b801206ca0b4c00906fd057e0048a9c828b0024166411380121122085c009080103ee0048498804f002401340eb801221b2034c00900d103660048906816b002447240a580121422051c00908d9028600488d0810700240a2407980122322031c0091181017e00488ba80bb00241bc404f8012213a015c00900550136004807880970024398404980923d5425a8f50809312ac7a740419cde394c25a8e6c807f474490d401d8b323fda00dc115024639ba009ce591e1a103c78a40098036004c027804d0012013c47b400980260124027803f0012007400d86910096255c25088e9259a0b44020404b8092004c18b88d28093013c01f8009003a006c00986910092012c4908927123e421423c8687026a4e7a027c01b002650dc02e800900c60fbc01f805f003a234c4818951276e13fc1eb403f8036004c00483cf052e00fc02f8635091a23dc1fd8805009d017e00d88f2809f063425b403f80261a4411680828037017c027804b00c6006c21882a1007e013c025801b086210ec0098009079e24d424480a1003a255c40289d68143013c025801b286a10c2041c2b5121d00fe027804b003610c402f80630542006c00980490096149c0ba92cd026a0b44172830f091211e4841401b8012017403183f5003604d424180130d2200fc0a08169014202d4041889e8143004c2d2801b007e04d4241869102d20c0c05082ff06e6229416a82d7104e31ac15f84791a0a2112050c0131d8a1f848268083057a22a2041c2c9002500fe09a8483002623a40a08169126a0c0c45c837310920d1439d83308073097c22d401b8092012c0b982d105ca0b8448b849b0026006c321880510fe18dc47b88d3002600241e7804f00964e2c36f87e707f21acc21a843b02bd006e004805d00c60fd4027801b056e126c24180130d22012419980390fc61f843f387290d660ad40098009079e00fc3f8893111c2254c45a8845111e057c2a681a9121602841318533050901867e28692809b1234244891e803b0174027806311b20fd200cc4790299005e2c581248027002402e8063123a0fd49ec805d0012018c1f783f5002611fc23a83cf0e2623dc47988d30cee243a009c009002623cc02e80630e260fd2009c40b286e004c40293130e39) (ReplayFast.packedGroup 6 0x4e4079437194ba2914310858311350db6341849b02510d9633c90f486b712ac78743598d0606c21aac35506ae16ea1a9c1d70a310d463cd8c0e863b098433c87e30fc21edc35793b880ab2a8402a8aa500162a8c18e86491fae27bc9d591d315162a7c1888a98863b2a5c5508aa300aa2a94545800b0506019c9898a990d7611e403e8677153e13fc1e7907a80ab2a8402a8a6a862311e49b887d70f0e1d742be848707b2405c5ff85f110310c062d780d9004e175a16cc1f305290a362f1828b887e18bc3b387c713c21052076c3d907960f1c18e80ec843b0f8c28785bc81e3035409c80f083e3443457a41d5808e010c20e41ab9eae3d6c2558ebc81b704ac2fe40b38e264c540598b0515d64d845718b0f08f216a40f840b38cf20b4c67187390e6e424c38a87930e421f6c17490991542188c4a4889513ba1ca413085a303ea06a431d883f043643c41e181ab216a087414581d50552036c0598411069640320f8d3d91325069e1a988208307169c0f881970b0e130433d825f0c6e0b6434d87e50fc61fa466183710f321ca436784d5221a3eec180828b07fa0d441888743051a069c0c14327897a0c9c9164353832e161c31281f304c21ce439b8cc320021c847dd8811280a219c13a835103aa3ffa1a6c2d524423f0c3c0434787f618bc26185f709d10d1622186bc86631694198413f8c6a125c00e4057827e02a402b4313892a0c4a19dc17702f22d5474743398fca16048d643338c721962198c1f306e619ec8db855521261f841ce4329a80230e2113c175044e175201fc57d007d0c8e1d583a10aee096a18ec1f913f6411a18bcc4b15060b64565431580061132144c72905110c4e46387e521090c3e54d8a76861303642ee41c983ae072478d43058faa1f8c86742ff8b721a720dac265036909fe2c883b284f323145fe40ad8b2202b212cc03d05f501260248eb91d6e3aea11ac235175a12145d342358916121c60041cd820e00aa0d1c1f30781052e040812328e9044e3ea87790fb21214317843f0ade193207fc58b0d5103d61ad85350bb9021631f8882810700f43c8405189de46c4346403da7b200f42c8814b02260be412983f305ea054c23f80510ce6172425085d502f10146129803d05ea052c0a9847f0226096402884a11b8d00f612b82f9007a0f74175403d85fe052c12c805104ae0be4129823b007a017c0e683430fda200433984910e6624041b1848111b211ec0e081a3226a016c0c8808305ea056c07e8dd501ea05fc0dd8e9f1d7a03fc73c8eb51c2e09ec04241bb9c6642020bfc047008a3c3207acee1105e3c1a02dc6010ff500f612c805104ae0be40a58481022201d417f84750226094c0a082f502b600f42ad85610b1e173c0d183230fda19cc89a8473087604ac24181730156008c010833903764bfc13f830309f603f46eb9135079209f407a817f00b6439c1e98fd10a0a2b9a01ec14b00a2095c17c815b05ea12040a0811105fe11d4089825307e647740e0872504f204cc0bb8173007a120c233809f2426022c302847b0c2216540d1827f060613bc27d868f0fae1f3c3ae8fad0bf609f411a87fd15dd09fe6eb8f5d0e5a3b9c13f908121ce02dc6c9427f9d5e3a5c7078c471232393213cd1dd05ea014417c814b0902050423a811304a60fcc09586730a5617242ea8179090631ec065827904fe0c0e294830484ff13bc27d868f0f9e3eb4181427984fe09e464b8b088607128c50342ff82b2052a17bc0bd006507de1a481f6833f01c40cf42ed8cfe195a140c0450dcd058630388548297058417c811300a209640a582ed02560a046bf810e85db094c0a582f5029e3012140c59104ae017c175836325b223ea0a5c161022601440a5815d1c920bd412986a1278500f603a831d261a00a494f803c82970bd40b0825904ae014417c811304a6049c0978a5b039a0bac48087ed100223640a58155242211c47f38869050233fc0bfcadd13fa299c5638c97030a12345b9416185f219cc2e983b882270be412b8259022619cc06c8161029633da0b0c16104b2095c08982530ce6173c06c85c907e6175455a416184b2095c089867301b20584082876e82c3096412b81130ce6036493d816102de1c7a0b0c25704b2044c33983f304a649cc29a833b0612008c01481fd0c21014617082bf04ae094c12c805101b2148408184ce80a30afc952825704b2159c33987ed0c3207b4167812b000a03ac480844f100223641b1805108ea1084434806b8b220eba028c257025603ac40080f9089e0964480843b1f7e094c028848302c612843b0805b09820584277868f0fae281c03585a505da2dcc0bf883285db169447a417f937207c4515406b80d605fc5b9406b8faa1d9431a841b008e2a2c4d6806b165505fe5d28b2d02fe286a0b0cbfd0fba0bb40b08b37144e061454942ed95122c9c0c28a1482c313042c28b45146e07d416b910a80b726f402d816116b62e2455b8a510d8230ba0b0c4ef0d1e1f3c0b08c2716ba2e2c9ae8a5282c31a3c3ec86b30f9e3eb42d290851f7223d45c1405b937a287c5988a8f176a2edc0f8826105ae016a028c3632576466440e8179029e054c1c5816100a21e245b642eb80f203ac339427d84fa2c52173c1450ce610a494c42818f960a02167c5f90cb90b364ef89a322e222fa164c62b05ae)) (q (ReplayFast.packedGroup 6 0x3f944ed8c4f004207ac29e825b0c4e00dc4b040178c3e0d1a000d317009e09dc02282f521320be402d820d115a093412885f9005e01d41a1801700ba494406683611f7e01540008ed51dba2f8488d400181ce00046f18f431e7a3ba4058812322fa00d40ca90808003039c55782ab05522fcc02f80b1000251d202fcbe11bf9017613b9099077231ec065815302b2056c13d81730f3e0474087839d28c600940de8dd2802f039c21d82371c5651445f9805d1b8a017c6f1833713622efc00b8a9080bf0ab415582af10ca420202eceb5211e0aac548402f85ea426498b8045009e016c10682f909e60dfc7d1833f0222361422680e7077231ec0a9815902b61e7c3aa839d28c600bc9cd81d91bf9016e13b80e705f20bd44ed8c4f1fce0ddc050845509e60cfc0a9815902b607dc63d879f019604743aa827b073a00bc9cd81d91e35013e02280e7003e127498b82f521320be411d804f05721ee40818163189e028422a84f3067e07dc1bb8c7b0f3e05640ad839d108e1b5470c81c5075a2aba027c98d00b601740278b071c422bb458c8be91621013e2c0861b0cda1c443eb92db15cd011600f849d262e0bd417c816702da0ae4027824d01523f94022405d963a2c0c2c5818c808b037c13e898d008a08dc5748b1d160603fc586404581be09f406290990d02011435880c90646056c1dc405b97e616045e78b1f161e1aa4575404f85f2007c0b682b9262e037c06282f52132030c4ed8c4f2426096c71684f31bae07140108455089607dc13e898d009e07d45f9404f865a022c8114045a2362bf457d8adf15e2499c57b4021889e19ca00fc2f5003e091c6818fe305de4f0c07289db018a4efa00fc2f5003e0a7c01082f5003e05dc0bd81531af206ba010c2f5003e01140bb401f80be007c010804582a60cba010c2bb0421007e02f82f502f2007c095852f0d3a094c2e585d112d6175200fc2f502f2031402f82f900f200840878127004a007c0748d0b00b6072c02f82f900ee0d0c17580ad00be0be402780a306f6056c94f804501fa2874246824e80b70bd40bc805f05f2016c03b834300c6056c022881d01c24aea022cf19008a017202dc0c505f20bd40e5402185ea05e403c80c500be0be402d80290042099406f81d122960a6c075860708e6067c0e5c37f0155067e17a817900be037c17c80770686018c0ad8341103a05fc02e40eb8aea0994010802902f2037c0e881911156078c0bf8c8b00c60d0c0ad805d103a038630e844d0a5d01767a48edb1e3236a409081cb0115016e08382f502f201e402f82f901c215842b8856900ba17a41f682cf0a5e016c22640e185ea05e4062805f05f203840ee82cf00b6115418740e185ea05e402f82f900ee0d0c62782250152013c056c81d1e923b6c78c8063024201140e5815b1b52022e017939a80f30314129808b0156023402f80790a5e25ac2b6407980be00f42264063865e03ac0d7405b8d1219149eb805b01c1017e03182f5033e054c0ad817702f204140628079007a094c02f82e70a5e4064056848085cf0fa4240407985ea067c0a98179018a05dc08282f901be01e4321800505ce0d54297407985ea067c0a9817901be05dc086810500c61204194852f00f2183494c835f05e208a42db435f82a6022c0bc432980060c62178c52f073e0e9c30684d10c060bc20cfc32f033e4fac0d7419f85ea094c19d82f5033e0a7e12993c2833f00f40a9832f0256511c0d740638282018c17a817680c704341ff814108e60dec1c082f506be04140bc80c50156094c031861d0a5e10ac001819f17e60ca45fb8beb21d2270414f89a90dda167c574936916650d7e1ff82f905ea09643218005085e19cc1af830e81cb4c5c68182ef13b603921d7cb5708f22d9a1d6c64b204d02be0b380ae8673166419c93e080b70d3c1b5805a875748341d1816909010ea64d0838f154103c604080f0874311e4092421f88f24134357821f03c90e767678e171afa370476a811f22ca02ec36b83d318a50ac630f82b1032a40521ccc02308110e5e089911e872710ec335438f8a9a1f8489f908d1f6d0e2e58f936916c50c3e279852e851f2a8493787d70f0e07e45e241f5946a2a845fc823f0b0249bc3eb878703f22e6a077c0ef0b32166c9418bc481df1f3c7ec8fad0b021e1c9418003071607cc0778aa1078246dc09a82d1071e04349958173061e027c1478bc503ea2892147c7870eba07e41ec83cb06e62742077cfad036603bc2648bc481df2fec0f98fad0b0246ac14780ef26be2b621c5c581166a07e411f8a0903662d94568848f20bd0a3e7d691ab161e0a3c2f593e883eb07d416b85a70d290e2682686af04590dfe03182fa86ab0bec339866f06d23ea20fbc52506aa07dc7c343798d9208fc0ed418d97e62c340c68ae886ef313c4ed845509e60ee2144c25f112a1ae43ea915f05110dd62b185610abe45c4308919e866b188c3108a7a858b42bc859862314f507b626690bf09c1074e0b681ed053213748cc415f9ce23e54086810507720cbc76c816302de05b421681231d163d640738df91efa02041a48ed90ed200cc42d8f9d02be51d4106821909e63c5c1b091b314ca02c4a3a9081041a08640e98f1723663bea0afced90ed251d4019820d0432095c42d815f0ba23c5c19a81c082730b1417d40f381aa) (ReplayFast.packedGroup 6 0xf447c86930fc21abc25f80358cda2662016c001168e00044e3801f0002000c022802d007a24ac33687d703e6162c129849b173e0494a168a38805b0004001803d008a107c552803d089a000449589c704c20be47a182f5047608540c4826b026a38f40aa8b550d61001e2c7851d0b56193c41284f509bd000e000801f0476001c016803500b6017461d89e916ce2b140f9826105622f1c30f896512d2120c1ec81f90f561ea43d887790e161acc9658003181e18bc21f8fa50cb612f428882b2800707e43d4904d0006126c61082950be2350466384b103c90176000802d000e00d402d805d0c3650643eb87870002016c11d81f9173d0176000823b051d00d60008bf6805b007c003848305f20bd40168bf3006a017c02e8bbf021a4d1c21993d516be097406f89e30fc24b9c0b9405f97e6186c00f8035093618ac241806900be0784599405f8336186c315805f17d601a423c81e105922ba40d98a2280d32eb44e780638b161bb202fd0850b3e1f848ed838912ed00d65f98035003e120c027cbf3009e2fac30d862b00be1f543e787791f5a4f543498ba71666169c7d2819b137e288a02fc66d1381013e5f9861b0c56167c8ed858b138100d6000801f09060bd402e8c0d13c62d7c55e82330c3e04dc2508bbf15621f943f1875d0ef23e9427f917118621f0c0b093b7171900b600f800709060be411d804f005a000c24d805f006a018c315904b0a22141c28990230fca1e1c03485811346261c166934912f901a600e81f9079e0f9447188e7077205640dd40638b32279c5b18bc3183a16040fa838b03e604040d98c3480bf16642be926d1542188c93791db0fae18cc3c381f9136603bc5dc402d8b32120c016857d24da017a016c483047601a4016806313ce268c4c385070e120b344be40638b32120c03486930fca1e1c11d858103f22f0c2cc848300d21a4c3f28787047616040fc8a930476120c2cc80690d261f943c3858103f22cdc11d859900d21a4c3f28787005a141c2c081f90e1222dc51391711775013e241823b09fe013c031802d80f2412c3f287e30f0e1de40168581139640144c3407993ce0ce45e740638b3215f468c805f954208bc5e7404f89fe120c11d80030936216c01a8391048100d601a89e7136a412c1ec85c30fc900d62cc8581005a1e9c7d6904b0d262d8c5e18c1d0bd60b62003c001003e120c17c82f5047600d40038599009e017c00282bd0ce60d3c31384ff205e15ec01687a71f5a1a4c31b8af5131a2b4c0cc8a7080bf0bd417c801f000200d4003804f090608ec250805f1356018c27f8069003a01de1ef83d916dd01a62f786370c6a1f745a6825527f9018e2cc802d0f561e9c3a68fad0d2618d43ee8aa91396259c8868c0680bf050434193b708fe0dec2ff86150c0e101c202927b0fda30fc0a385e706d6096c034815d0e4602640b9802b01be0884114860b0321013e241823b0afa013c02f926f2832178483c801d0fca1f843c3904d005a13fc3f68063276e297a031c483045a049202fc57d0b32120c11d87d70f9e1e1c7d6802d0b824f7c27f87ed00be0f7c5b9405fa76e1282027c57d000a0af4339861909fe506481c802c800f2fd401a805f003e120c17c82f520362a7c13b86530476013c4cf88950fae1f3c66190011f5a42145f5896716b2065c7748e930406001c05b8d62809f188c11d826100c609440278beb210a18cc2cf82690fc2476c1fc86af13521a2c9db81da80c70e3c16b8979112a00643e780631499017e00f848300ba0be411d805f159e2634537889500321f3c57a80639f5a259c519405f8c6e017c4cf8a7d0b16225431187d723b640042a8859f10222fac4b38b5880bf0d34608898480bb2c744f1834d16bd013e32291710bbe4b8c3918144806b0be4027896700ba017c0008bfd0002016c11d80350f5207e40318bb703f2006454a406383f226da00cc6210031017e000805d00b60be4027896705ea08ec7df89a516ce2a0445e8b5d2572065c01a82c5066a3bac7748e93040a1ea43eb82db0242154480086fd0b82087406e91930405017600082f9009e259c11d8c39185618844f29345042a2d82027c00117ee0004027805b8afa16044f4404f800208ec02781f900b62edc711879d1779016e11d804f03f2000417c82f50c4e0af471185c10b7e01ec27f831b25f619cc2b3844f1fd62bbc095827c809f1ea401a804580022ff201ac6af000249bc5524021800a19ca00cc1970429000617a9099003e0be411d9317093a000401e9427262a3f9c00c8bcf150e008413e80f9006a2d8c61a821b14c100d62c5803514122cfc5a9878f166900d629d80b3148e295c35f8a2480432b4458f80b31409006698b8001003e127441c931505f2509c17a9099090600644c6802115a629c45768b1121822c1c00b8b18804320e430d858b0042049433687d5005e2b245708a6904c250aa017c4790b161aa42d48a0080432b9c58086a91615006698b800105ea426417c9427262a3f9c9d58629003e127411d802104fa049c0b6802f05560abc01a861b008a2cfc556801913ed01160228a0913e627b40a4845b12d901160d4821b1c3e39ec6e9808101e500d653f8ab9043627e2017d0991fce09f40b681271bc63ad47838e7f1e7638cc10c94628043058c13e4001a62e0bd484c82f90002)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec1888a2a843b049498b821c844315f423c821f090e0f649d8421d843a2fe42be8bcf090a2e6c1b9859b043e0f643ac83c706562fb210ec12525062f3c5fc857d0d522e6a10dca6325662d9210cc0030129047e40781728177047c05d408d811a4a1a10ac3cf0b2e141c01f42138282120205cc0b9017a35f2108c61b0c3e29fa102ca110129080e2be81f90f52087c09241f183e226320c3c18723d20742000c375000101ae035800080c3018400041f58b720de20f6c267000107ae180800083cb09fc00041e384b200020efc3090001077659180008107020c00041dba7b2000207ac0f500010766142800083a7207c000418b831600020e8d0730001072e2dc8238801f003c00041c994da00020e2c84b000106f62dc861c819f033c00041bb861a00020dbd09b0001042e0858000804f009c000419f89ae000202cc059000106662dc921c83231d24000418d8e8a000202fc05f000105ee2dc8394802b00540004163a70a00020b0d44d0001036606c800082ab2364000414d8b7221620a2d3c7000104de9d58000825b4d840004127a5be0002088d315000102d605a800082074cfc00041018b72479207fd273000103f647d800081e720a400040f188f60002077c713000103ae1f9800081d315cc00040e78a560002072c5210001038e2e6800081c3171c00040df8b5e000206ec5ad000103362d580008197164400040c98b1e0002062c537000102ce29a800081630fac00040ad8b7214e2054c3e90001028e2ed80008143176400040998bae000204ac5dd0001022e4fa84ef1036476c3eb85a5198625c44f6910d143d02160fa897a8103121c10f906e80f319cc0ef8bb080d304b41ac40638c460c72030c0031a89017e001944c80bb1a0c434405b87a60182022c1ed05250006022931700022fd45fb81e11731011e24490eb07121f3c3f09071036e1a4a022c00108b2011411a8039008e2fca027c479072d011e5fa800108f2011c5e693cd1731011e5fa80010ee241c43b287790ef624145e6861b08f20fec317807d087e450c35593b3097212dc1a58121266901165fb800117ea11e402290d3179901165fa8623153d00060228047223611345e68125000209dc18c849d17322164989822a808b00e40228000808f000498b804597ea2fdc5a08c11153d0006000812509362be408682e1212100060928af9000201145f9400185c22fd40008a9f179a2fdc31186351382018c5cc4045808a2fd430d8653008e2fd40278bf6808f2fd49898067223642945cc404597ea120c9548067179a0a0c5cc403d85c24cc201cc2e9000100be30f83fb0cfa18bc3da82ed0ec613fc85b9142805b12141fd862f05460a6c07c82a5082e1f243554013a6fe1a6a008c14101c605e2000cdc3005a00440098c0d0c7e2a9c31185b5147e49a4600847900022d240a68b02802718fc008802d0b6a42640018033000249a400d82a5002608fc4c789c9107e266a009ca41147a286c51d89f1140225d4504863b0c4600e2008c001005e004c01e802d0c7e16d487d909910fa004402281a91e2a3c2c220840f05a63964093816302da387c73d80f11ba50116022803d000600cc11f898c802300bc31f85b5213221f40228013007a00b487d804700223d3478681a9043237bc0b380c302da3a146cd8ec715b639aa008c02f0c7e16d484c887d008a004c01e802d0d024a7490991ed1f4246042a780110a02032c57282d31661011e24183d900b613fc280808515ea06a44ec4045805e18fc2da9099000221f4009803d1b86011c022832b17310116786804503522ba2023c02f2132000401e802d1b864a7457c80cb05a62d02022c69f0b2a3d3478681a904322c749348b0d08f20f32017c02d002600f431f90fb0906370c00d82bf00360a9484c82370b6a26449348bf50b16011441f8ae9005e2c32022cb510d522cca00dc00305f5004e01680132132370c11b8bea8027011c01e802d0c7e16d484c86810036000c019800105f61994009812904260112009c665057e04a443e8012803719cc31f8047213223fc01e85b521f6185c16182c110fa05fc0018033012a072400d804d018e032c1098f151e2612d474f401b81860d0c0b6906312b6006c9cd4047807a00b431f85b51b8642649098341067e4604014867325a2313c04a403d805a00f411b863f21f6120c2da9099008e28c402d84ff0a020214517405b87b2136c51087de808f18fc2da8a18808b40447a6403d8c7e16d487d8dc321322954511849d14ba29141b88479149a0ccc2128627219100060008790805b127c87d401f808e3dfa00cc5b90c19001e0238349210212ea001c05b008a00b40018253007a007c241800714c20bf4550400784a600f4241800712f60b5c1d44007807a094c29d825709060be417a823b0b1633641a68a051542006444a83c1149e1f5c3e7813520023eb40e9908502e6295c086800680b700b431580450006094c01e801f09060be417a823b00b601740f9805f04a628da02fc62b0e12071c12a82d711ba1f8c2fa825d05961d9481781a515520a6421f931080bb261c0c2897c80b718ac02d89730e12260202dc61b0c56162c66c86ed143101160168003003e120c01e82531412169c022849b168a016c2c5899d03c2265a02dd26d16a6283459a4045968a094c50485a70906) (ReplayFast.packedGroup 6 0x3542228344841f016c2e287d50ef2186c96486ab000600cc0e18075036601ca02dc0910426083c02d8bcf093648f418a852e80b7084c033805b1735084e5a1820f26be4edc5e783f90c6a4f840318aa0841f04942be93f483b7076c550420588ea11fc09284610aae01f41e0808883ef2fe405b8b45154613c44e241f187a61d7a0f5c0030106025490083b883d319cc3dd80c501ca042c3e68480802f005c2f240ed802e03b20edc0170435070e00b8530837f005c1d741b1802e0d420d7c01704f1066600b8982832b005c181407b802e01ea0bdc017107505a600b8c9282af005c40e4151802e281a0a3c01703d1050e00b893a826f005c49b4131802e21aa096c017134904a600b8afe823b005c48d4113802e2d3a088c0171555041600b8c1e8203005c25040f3802e2b52077c01716ad037600b8ab281b7005c52440d3802e2c4a061c017176502de00b8bfc815b005c54a40ab802e2a02051c0171311028600b897e813b005c4ea409b802e273204bc0171829024600b8bfa8113005c5524085802e271a03ec017168d01de00b8b9e80eb005c5e94073802e2fc2013c0cb01be009c0f580b10145013e0a089390ad21584954868321ba07240278105044d01c670b840b22bd014e05b8ffd0dee427c92a8480809f428c9dd80a0809321d443c835303e1010e321800501e500fe313900b0c8a0afc94a8073204d00e69548066805f0aac017403188fa4f9c871402f8c6206a4a2a402d88fa07ea00bc02d022200bc016812d03b6049441c813701de01543238bd117de2bf412f8bf9002e2e72017c02d03b600bc018802d022201545cd804f01de2e42017d317005a04b40178bcf074200c49e683fb0ee204dc088864715f62a841b28bec806300b40968124805f00b4226812d074200c421f8283005d00c601c80310c3600b401f813702220ba484c862900aa09845e5845b137100fe016812d179100e6016812d090e122c5e440318e8e186c016844d025a0e84852802f80ce00b406580dd0d02000c09b82e901463b0484c8f95028a17e4054839f074648ac0df84e2805b00e40178483093a127c10e802d0016010c3a383a127b600c2017c03905d200bc0bc8141043a054c8c78ac1005a010c1ae8215167d00be17486a305de4c5c1748039005e4e049e0931e805f00e4174918f00e202b40e19317242631540618ac1000601f46dd833b16aa11d408e802f00a64aa401f806700ee48f4309817b01a20304024822503ee0a02038d31705d2463c01c868100fa36ec19d807108ea1a94017855b0ad24aa40b492bb0bfe17f403a810080fb2b040a9808906b901c630385f900724c5c174918f067611d401792a92576050c0b48561015601c408040698b26019a022c3e102f9010e0168b44805f00b43a3821d167e4754092802f010900c610e83a100fa0e945968a7502262cba00ec01d2492086409882b4803b113452183630686051c16082bf0cce1984098801d056a492404884810d0601a409482f9142200c410982f302ed00c673980d300863a7408d80311ebe1204341845900ce3a542328c4d099a0114634809d1e3e03049cd838d248a454c0ca82431dc502465218363068604c415f86670cc2007415a92490706026c04881b102520be474e8f1f14220304739811b0086025c70c82430065026e23f815102ae026c74e8a11189a0bdc6e5409b857e199c330823705ea128440e81771a9e036a00ec01d14860d8c1b382f90135059e0b3815c80bb24fc898904a803b019c11b924907be11340a38a430332198433382bf068613ac0d7848300ba08ec7c6806707be15fc2a1801d0c6e2bf202ec1af00ce0f7c74e8ecd1bc23e44434805d06da179c73982b70409026e9248ecd1ebe3a7409883830762026c259844d187e34ec3308667057e240409485e71eea39cc401820480d730fc227810b06c601aa0cec32506563e9c5f7414d8e4e3a22049d42f093606f42974077812601dc11b8067093a00e45e887bf029a2e72049c12500ee2f44033820f00722fe203bd1d3247a01dc0ce407f84ea0824a0280d500fe024a064c0a3012a03248e04201a23e2e6a0e5cda304023bda042c02d166d00fe0428a37039600fa112ce9b06b63c42101c369145107d66ce82011de506e67d68cdf20ce282209dc05920b1028600180a081db122c2478bd2817f4b149aa4053a62604b41ef8066805b049403e93170f7e00b45ce802f87b22f440298bee805b01f498b8125043a00b4017876d173a2f444e283fb06e616c432380be805f01f498b87bf024a08745e88b9d15fa098c01740bf8b0207cc14a80bf051900be1b9848507f616c4323800b00aa0a2c0178547017d00b62d8864700fa4c5c3df8125043a00b48a08bd1173a24444e283d906e612141fd85810486091405f87670efe450c1938416817f0f642cd875d0f0e431a016c1250c8e01f498b821d05c600b45ce89ff17a100b63df8869173a2f441c38be70b2627140fa81b9001620b4300802c80fb049410e931701da1ecc23c894b0fb21acc3e790710faa1de43b291d50c36233c5c88b9700fa18bc1fd848508be04ec20b85130a2212dc25c824b017d03b610e861b0afa4c5c1b9859b044a083435d84790442121c1ec8203043e23b44a58081202e11143ac87a90f9e02f42fa90711fb203b487642258c36)) (q (ReplayFast.packedGroup 6 0xac24788b6805702dc0158b63163e00be31b8184805702dc315861f046644745698b5b0fc60aac12f81970e421ca43bc8273050e282c8af4027946e02dc34b8bef116e123c00981850fc62d8c5698729005d005e4e280070106050405b801726be02d400a84a4802f001c0418003016e19ec033858d004e1694247836f002e0b440ca81d300561d6401e87ff1f6607cc5a2403d800e000c0728155012a25540c8402b800e1ff48e6809f064a05540cf4017800e0f4c1b780b7091e16942c68083000619ec0d08ad30c6e4fdc3af87e5013e1d748e6832502aa2cfc976801703de282417281b6804f001c04180b715da18dc59b82d5236e424c3f4802b0026009c3cd402b800e02dc0418aed166e0b548db87370e42097c0e982e5176a134c0f14027800e02dc0418aed05aa010c00287011769005e00387e30e521f943c981a90786515427f82a5012a058c3f68673285e4edc9f1400b96a647645874009800e037c0658027015203f2003c007001202da003c0070012005ca0c87d70f0e15f40e181f900ed001e01e80090afa002c003862324de1f5c3ea87cf20021e1c3908fd9007e027407780c321b607cc130875b09fe00ac1c1807f0326065c97d80968057002401e803f013a15f4003926f0fae1e1c06181f9048a0f642cd87cf1fb203bc86d83a10286002c0158005041a019c91e93591a6232e4255814b008d00fe0038009041a49bc3eb875d0f9e41c403b84790afa166c1ec808106e6088424383cb02961182003c03d001215f4051813101ba02b423c859b07b202041b9821f0442121c06880bd0eb21df40918243000e0f1a01ec03d005700240448085001215f4015803f08fa019c23a86790016188c93787d507423f2c1fc807d028e01d4130806525c201ca01fc479026a05040df80dd03460272015c0090afa1a343e790711fb200ac0228135007e47cc06e80ef21b60272023c57d0d1a1f5c3c3875d0012166c1ec875b03f20f2c0fd81d706ae0dcc091813721010116015810105ca055c0b4800916aa01147cd815b00a60214023807c80a715f434687d90d662f9425c8e771af602ec70a4047800600ac17281570afa0024346816916aa3e6c0ad813d00ce1f3c8388047003a081472088230236014a023c1f30f9e3f643eb900105ca0024106857d008e015437a86f70dfa427c91d8e810f1a0b7202ac17d28960422023cd671b1e0e14104404587060f7c91e84811f1500ae00480450056122c03b4045808a056c001814108fe48f4060800900f6019c2be868d0fae1d741068be503f6048c0be86f50d9a400c08b8076808b05042be800b008a0f3c0de82ff084211bc5c385ff0c0e120c0ae81fb04060e4a022cf8d00120f6403b403f8136044c86d81108057002403a401980aa03ba004c009008a00fc00c859900164edc3038407080a011c59c89b919b2021c9b48a2b05a22bc402b82bf036a00aa023c0452552120c9db860707f217fc00c857d0016194c31a93e10fca1f8c3f38cc30f0e1d9435981d5008e0f6409f875b03ae13fc335843b082e105425e811506560d2c05e817d21021be44a187510a2d011e59580631515011603383df003211f401f800b0ca60e6c65887d70fb21d5c3c386b32372011c25d84b702460d5c223876b0089011e2478b90807f002401ec00b000a024a00cc0090b3200fc02d803d26be2d340238009007a4edc20286070c2a00fc9af8b4d0362016c00582e1057e452c0d2805d148206d402b801880bb071c16b90130f4100f601f803d17a1011e9b48b06807b019c02d80090b3200f4996849b08ea48f40238b3726d22bb2023c0470cf6123c69b81ff0fca417c57e405b807e0024023867b139600f4996935f0936263423a8067247a26d431b848f20f234dc0ff87e4807f00240a0804700b600fc2bc854b0b0226ac4be80a5136a16cc8de89de807f166402393e10fca1e1c2de848d138a13fc02d875d0016194c48a8911168a28dc1728b9d270e2a8c57e901f033a2f9c19e8069007d016e02d823f1389016e9f087e50f0e011c2cc85c10b022712004c0090249011e1ec8b9c8013002402d857d141a286459582d7282a2a2a004c00900b615f42cc8a0d15be1954595400985ca016c2be84590b3228342448479052e1e1c4d6839b17422e44545863300124abc023405b968a016c02e80d5173a2f444e281b30b0207cc1898bee81ab2e745518a37138a0b5c2c0833080bb4f843f3909700b6102c02e82e1092618d422c859902024f8483a831f0fc604d43b2817902d2027c07c907d095e0a845ce405d86e62e7202dcb45138a4e1c57e401b89122b4c50489a316b6060c53f4019839a0a72005c0d501b60b4400c805b00360a940d7800b168a0b5c51b805d024a12248a284ff0a0e45c45f7405d81aa036c168801900b6006c15281af001605047e4811d0f7e017208ec1411f921e6a06dc01903ed035600c8bf880b7006405b405581a6036c15380dc8033016c02a811d054a166430d857d00060bcc2e2926d00661f54241877906fa24fc28885130876111425584a9065e054c0ad8159029a05dc0bc80b91c2e03548cb801902fe1af208ec01b05a21c3a02ac0030066015415282fb05ca070a02ac07d00b617143ea87790e42000c019861b041e05ec02a827104de073c30d811d010a04a40c482450ade) (ReplayFast.packedGroup 6 0x1f543bc872103e6162c0018033001209841e091b705a20bec15286b90d5609bc0e7871704da3b6c8af826d1ca605b46e04011800a0242007c00705ca000c0a08179014e0722004c483000a003425f800f00ee121c00482e1002204340bb8141002603bc13080dc8023122c03a4009801a00140078077090e122c25f848302f6004c004801101d9002600682f305ca002403392a9013a162c00c4013826a050404e818901dd0046003800500060bec43b9381054a00340bb81c9232e00ec04e810501ba034c0b081270c620a240e88198801f120c002800d091e1224246800f02ae26bc6918b2f151a04342c581f305c2455c1e0400f801a001425f800325520504017806704021f543bc800f05c20bec7e482a50f662f3c962865a801f001c0a0800500062e440e4806f00da4e0409c8009800600cc168800d0b1211f400284bf0d1e1f3c7d687d50ef21ca400482e5001e282400882df047a076c055817b14160aac0f3863d0d72060475a401195a22284079400f844617bc0bd93270291002616884bf05ca26340dc812d014205ec047400580220b94003800f0586004400481d301be0b040418003007a07740029149014e012c06c834300be08c48f5802501ee004c0b3832e802703dc006806708fa13bc3f587cf1f5a1f5c66184fb0ca6004c240810f002a04642418151000e13bc8428c97006613f459f86ed01720b540248a688023003c1798007001a003c16182c1002207ac085806708fa020c002801702a20c5c7ac4017800e03c40e283610d0900560038163002e4aea009c007012a058c085942f090100460078011000b001400e4011801e0b041618011002611fc080802a8027001c008800f02b611d40418003001a019c2408589002602540c6852f01ca1fac24187cf02a23eb426c4013800e004c07881c500524832009c58908ea477c3f587cf1f5a05440dc8033131a004c0e5944509563bf2009c00701d6120c23384650026136406681550e3201e2009c00701c2038c0c786088023001c00782f302b6054c16082c30106000c32180430026120424d801102f2031c2974013800e03ac085809503760794059866506420c1c672400f800e020c001800d001e11d400a802703c605640ad82d102e205bc00d86730266036406784810936004a00dc005003611fc080401b800e11d4006801300350056003801f000e003c0a98159002a0014010852f19ee02cc0f44015800e078c168800f02b605640a984750106000c0068015018a039c072801309de1fac1c1847f0f9e055c7d680230056208c099816b1bf6455456681508047001c0598153001a00dc0d6812b004500560038475001a02540b187ed07564aec078848109de1fac0a280150f9e055c2ca8fad1ba20542011c00708ea020c075801308fe310463483990ad5004e00380e709de1fac3e784fb01ca019c0a88c971f5606e40288a02801f001c0418003001a003c00980b301ca078c19781ad025604bc0139357005e008c7478174805f11f401c83a0804f001c00fc2e503c5004e3398005000e00340018163001e1fb423583a10ce6016400f833f02ae004a011c1651019007e003800300b2113c04a820b00c1003e0038003001e03340aa80ff01ca0514211801ba7c60252007c00f0ce600140038003001e025433992270fda058c041800d187e078c0b882e5084207041d0880c801f001c04180eb0036003c94e924d0772310c185856a801f001c00d81e301d600141dc8c2524f2003c011802905ca07f200dc00703c6006c002816f14f1006e00381e305a2003407384fb09de13fc241808305ca054464b93290115004e00f80030e4a3dec7988ed71e8a3e64090834b01ad00060038000801b001c001801b004e0b8417d813b000e000c01382e12672003413b801300560404205802f0772042c434815f007e053c0578c031db100fe0868173229225540ae8523080603da017c007004e004c001800d05c24ce40158101021a09dc240815302b2056c085879f0182010462b80708057001c297832f02161202000c0010315009e0d7801b800e000c00980830036037c17282fb05860b04004803d03ba46d402680d903be4eec07a83d7004e12041974027820205b43f9401b9546001c0418027016e4dfc00986750006006c02181030949006e0038083032a194c05b801b005600bc31b8891131a069c8db402f816e1a6c3f08fc1236e2712015c0b715ea00bc52840278026049200bc3d7003a1fb2009caa3000e000c4e280b70282005c00982d105f6009c0068fc9267200ac3cd803f00ce11fc1bd810b00d60ee201fc007007e02dc9bf82d1006602fc3f2875d0ffa473404f8217064a05cc52c81ed020e0a4201fc0b7144e0b5c59b402b800e05047e48003001a0bec05b80b5023e04740c38067013e029c8a481d900b200ac5e18ba9087e072c019402b816e16943fe875d0fca02fa013c00700060b4417d8141016e21dc9c081950392037c05a811f08a6019c1f788b7229200cc06483d30f7e07d2009c0070282000c05b801305ca02d417d8067023e027c053914903924b143cd8027116e0dbc0f84027800e0b94001800d030e2c82009c141000602dc01382e11f920bec96282a50056120c00987e30fc21de47e091b716c608443558b4c805711340d54027800e02dc51b80270206))) (q (q (ReplayFast.packedGroup 3 0x440028aa1071e0b4425f91d915d600045dc4015944a0784523400f800e004c006800900220e3c16880050282126ca178edb02f2013c007808d1315004e00980051685004e00680090022186c001801305f60b4488e87e10d5e00d2009c007001a0024008801300ce032c30d8003054a2cac2d293d508721f8c3f084ff0ef21abc04a80e9127e02a4058843b01f60bcc457866d12de0ed2009c0070c56186c001803308fa16247ee86f3060a434422887d70f9e1de416890011f5a0bec44c889d0d26265c15285510b4e24fc1038014802301f404280110026022200ac443088a40d2009c007001a186c33687cf1fb2) (ReplayFast.packedGroup 2 0x2c42ca80fb24da162c4c64005801a002400880130002066c168911d0fc20b1c170898c8003001400684bf00021f84357866d138500060098011001a00240028aa1071e0b5c8428001001e02fc00b8a248003004c008800d00120014550838f05ae0b4425f8015002e07840058001182d005e009800d0012)) (q (ReplayFast.packedGroup 1 0xbec152800f09fe075c04a800b079e019c018847d0b1202f4164802d0492111438d400f8c360df421c87c10a8a473a005c0070196000c04a80990152) (ReplayFast.packedGroup 0 0x7001a000c00480330022004c000819b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26149 : (runProg 6 (evenMask 217) (s26149,get4 s26149 0) p26149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4133 u86 86) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,Z5213,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z5792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7042,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4336,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1349,(R (R Z5339 u90 90) u93 93),Z1349,Z1349⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6158,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7367,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4570 u42 42) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u1 Z1677 1),Z5476,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2667,Z6482,Z2667,Z2667⟩,⟨Z3500,Z7574,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5078 u42 42) u86 86) u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),(R (R Z5671 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6803,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,(R (R Z7832 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4188 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,(R Z5263 u103 103),Z1158,Z1158⟩,⟨Z2219,(R Z5837 u126 126),Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7111,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z291,(R (R (R Z4381 u42 42) u93 93) u106 106),Z291,Z291⟩,⟨Z1392,(R (R (R Z5379 u42 42) u90 90) u106 106),Z1392,Z1392⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6292 u64 64) u128 128),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3260 u128 128),(R Z7423 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4604,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1762 u106 106),Z5507,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2697,(R (R Z6600 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3566,(R (R Z7659 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5112 u86 86) u93 93),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1954,(R Z5717 u103 103),Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4240,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1189,(R Z5283 u126 126),Z1189,Z1189⟩,⟨(R u48 Z2249 48),Z5962,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z3027 121),(R (R Z7171 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4474 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R Z5415 u90 90) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6338 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R Z7466 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4676,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1817 u103 103),(R (R (R Z5547 u42 42) u93 93) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2717,(R (R Z6685 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3620,(R (R Z7722 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z968,(R (R (R Z5153 u42 42) u86 86) u106 106),Z968,Z968⟩,⟨Z1988,(R Z5749 u103 103),Z1988,Z1988⟩,⟨(R Z2883 u64 64),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4291 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z5310 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,(R (R Z6028 u64 64) u128 128),Z2319,Z2319⟩,⟨Z3088,Z7244,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z421 65),(R Z4544 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5455 u103 103),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2610,(R (R Z6398 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3420,(R (R Z7500 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R Z4722 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1857 68),(R Z5583 u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z6736,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3691,Z7801,Z3691,Z3691⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5186 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,(R (R Z5774 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u57 Z2914 57),Z6990,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4152 u42 42) u86 86) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5225 u42 42) u93 93) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u106 106),Z5806,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4350,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1365,(R (R Z5361 u90 90) u126 126),Z1365,Z1365⟩,⟨(R u48 Z2404 48),(R (R Z6168 u64 64) u128 128),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7391 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4576 u42 42) u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1698 65),Z5480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R (R Z6492 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3527,Z7601,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5087 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1933,(R Z5696 u126 126),Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z6826,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3780,(R (R Z7836 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4198 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R Z5267 u103 103),Z1165,Z1165⟩,⟨Z2224,(R Z5858 u126 126),Z2224,Z2224⟩,⟨Z2999,(R (R Z7117 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z321 79),(R Z4392 u93 93),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1397,(R (R Z5388 u90 90) u126 126),Z1397,Z1397⟩,⟨(R u48 Z2459 48),(R Z6302 u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3319,(R Z7431 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),Z4626,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1771,(R Z5531 u93 93),Z1771,Z1771⟩,⟨Z2701,Z6634,Z2701,Z2701⟩,⟨Z3575,(R (R Z7672 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z935,(R Z5134 u86 86),Z935,Z935⟩,⟨Z1965,(R (R Z5723 u103 103) u126 126),Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4248 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1207 u32 32),Z5291,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2276,Z5978,Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R Z7190 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4494,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1470 u30 30),(R (R Z5420 u93 93) u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7474 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),Z4690,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1827 4),(R Z5555 u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z6694,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3637,(R (R Z7731 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z976 4),(R Z5160 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2000,(R (R Z5753 u42 42) u106 106),Z2000,Z2000⟩,⟨Z2892,(R (R Z6958 u64 64) u128 128),Z2892,Z2892⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4308 u90 90) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5316 u90 90) u103 103),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2325,Z6077,Z2325,Z2325⟩,⟨Z3098,(R (R Z7271 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4548 u103 103) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5460 u103 103),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2634,Z6425,Z2634,Z2634⟩,⟨Z3427,(R (R Z7521 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z747 79),(R Z4731 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1863 68),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3722,Z7812,Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5192 u86 86) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2068,(R (R Z5778 u42 42) u106 106),Z2068,Z2068⟩,⟨(R u57 Z2919 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R Z5247 u103 103),Z1132,Z1132⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R u121 Z2942 121),(R Z7077 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4363 u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1375,(R (R Z5369 u90 90) u103 103),Z1375,Z1375⟩,⟨Z2412,Z6186,Z2412,Z2412⟩,⟨Z3211,(R Z7402 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z546,(R (R (R Z4581 u42 42) u106 106) u126 126),Z546,Z546⟩,⟨(R Z1734 u42 42),(R Z5486 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,Z6522,Z2683,Z2683⟩,⟨Z3534,Z7620,Z3534,Z3534⟩⟩,⟨⟨Z859,(R Z5098 u86 86),Z859,Z859⟩,⟨Z1942,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1942,Z1942⟩,⟨(R u117 Z2782 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,(R (R Z7842 u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4212 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1177,(R (R Z5272 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2237,(R Z5864 u126 126),Z2237,Z2237⟩,⟨(R u57 Z3003 57),Z7125,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4408 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,(R (R Z5395 u90 90) u126 126),Z1409,Z1409⟩,⟨(R u48 Z2467 48),(R Z6318 u80 80),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3335,(R Z7439 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z592 68),Z4640,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,(R (R Z5536 u93 93) u103 103),Z1789,Z1789⟩,⟨Z2706,Z6653,Z2706,Z2706⟩,⟨Z3586,Z7682,Z3586,Z3586⟩⟩,⟨⟨Z950,(R (R Z5144 u86 86) u103 103),Z950,Z950⟩,⟨Z1972,(R (R Z5730 u103 103) u126 126),Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4257 u90 90) u93 93),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 Z1216 96),(R Z5301 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6002,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 Z3041 121),(R Z7198 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z387,(R (R (R Z4514 u42 42) u103 103) u106 106),Z387,Z387⟩,⟨Z1553,(R Z5428 u93 93),Z1553,Z1553⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3385,(R Z7479 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z687 78),Z4698,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1834 4),(R Z5562 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3645,Z7784,Z3645,Z3645⟩⟩,⟨⟨(R u4 Z984 4),(R Z5169 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2031,(R (R (R Z5759 u42 42) u106 106) u126 126),Z2031,Z2031⟩,⟨Z2901,Z6969,Z2901,Z2901⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4314 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1311 u30 30),(R (R Z5325 u90 90) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2346,(R (R Z6100 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3102,(R (R Z7289 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4555 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u79 Z1599 79),(R (R Z5464 u42 42) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2658,(R (R Z6448 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3445,(R (R Z7551 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5062 u86 86) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u53 Z1879 53),(R Z5662 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6773,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,Z7819,Z3737,Z3737⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5199 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2079 u103 103),(R (R Z5782 u42 42) u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2926 57),Z7023,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4178 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R (R Z5258 u42 42) u103 103) u106 106),Z1146,Z1146⟩,⟨Z2213,Z5831,Z2213,Z2213⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4377 u93 93) u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1388,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1388,Z1388⟩,⟨Z2439,(R (R Z6230 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3235 u64 64),(R Z7416 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4586 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1744,(R Z5501 u126 126),Z1744,Z1744⟩,⟨Z2691,Z6574,Z2691,Z2691⟩,⟨Z3546,(R (R Z7631 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z885,(R (R (R (R Z5105 u42 42) u86 86) u93 93) u106 106),Z885,Z885⟩,⟨Z1948,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1948,Z1948⟩,⟨(R u53 Z2808 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3799,Z7849,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4230,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,(R (R Z5276 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2241,(R Z5871 u126 126),Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4416 u93 93) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),(R (R Z5410 u90 90) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6325 u80 80),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3352,(R Z7456 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4646,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1813 u103 103),(R (R (R Z5542 u42 42) u93 93) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,(R (R Z6670 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3594,Z7701,Z3594,Z3594⟩⟩,⟨⟨Z961,(R (R (R Z5148 u42 42) u86 86) u106 106),Z961,Z961⟩,⟨Z1976,(R Z5744 u103 103),Z1976,Z1976⟩,⟨Z2859,(R (R Z6931 u64 64) u128 128),Z2859,Z2859⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1228 96),(R Z5305 u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨(R Z3074 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4534 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1571,Z5451,Z1571,Z1571⟩,⟨Z2602,Z6377,Z2602,Z2602⟩,⟨Z3413,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4706,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u68 Z1848 68),(R Z5573 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3682,(R (R Z7793 u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R u4 Z990 4),(R Z5182 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u48 Z2038 48),(R (R Z5764 u42 42) u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2908,Z6976,Z2908,Z2908⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4327 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1344,(R (R Z5332 u90 90) u93 93),Z1344,Z1344⟩,⟨(R u48 Z2351 48),Z6118,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,(R (R Z4566 u42 42) u106 106),Z493,Z493⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5469 u42 42) u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2662,Z6470,Z2662,Z2662⟩,⟨Z3471,Z7561,Z3471,Z3471⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z5069 u86 86),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u117 Z1903 117),(R (R Z5667 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z6789 u80 80),Z2753,Z2753⟩,⟨Z3756,(R (R Z7826 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5206 u90 90) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R (R (R Z5786 u42 42) u106 106) u126 126),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4124 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4134 u86 86) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1097 u30 30),Z5217,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5794 u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7048,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z187 1),Z4338,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1358,(R (R Z5352 u90 90) u103 103),Z1358,Z1358⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7369 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4572 u42 42) u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u65 Z1689 65),Z5477,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6484,Z2668,Z2668⟩,⟨Z3501,(R (R Z7577 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z833,(R (R Z5080 u86 86) u90 90),Z833,Z833⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6812,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,Z7833,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4190 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,(R Z5264 u103 103),Z1160,Z1160⟩,⟨Z2220,Z5853,Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z7112,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4382 u42 42) u93 93) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1393,(R (R (R (R Z5380 u42 42) u90 90) u106 106) u126 126),Z1393,Z1393⟩,⟨(R u48 Z2455 48),(R Z6294 u80 80),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R Z3261 u128 128),(R Z7426 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4608,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1764 u106 106),(R Z5508 u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2698,Z6614,Z2698,Z2698⟩,⟨Z3568,Z7661,Z3568,Z3568⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5113 u86 86) u93 93) u126 126),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1961,(R Z5719 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4242,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,Z5287,Z1195,Z1195⟩,⟨(R u48 Z2259 48),Z5966,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3028 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4475 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R Z5416 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6340 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z634 78),Z4682,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1818,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1818,Z1818⟩,⟨Z2718,(R (R Z6686 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3632,(R (R Z7726 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z969,(R (R (R Z5154 u42 42) u86 86) u106 106),Z969,Z969⟩,⟨Z1990,(R (R Z5750 u103 103) u126 126),Z1990,Z1990⟩,⟨(R Z2884 u64 64),Z6946,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4294 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),Z5311,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2321,(R Z6044 u80 80),Z2321,Z2321⟩,⟨Z3092,(R (R Z7247 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4545 u103 103) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1586 96),(R Z5456 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2611,(R (R Z6400 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3422,Z7506,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z744 79),(R Z4724 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1859 68),(R (R Z5584 u93 93) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3718,(R (R Z7802 u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5188 u86 86) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2047 48),(R (R Z5775 u42 42) u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2916 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4158 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),(R Z5232 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2189,(R Z5809 u126 126),Z2189,Z2189⟩,⟨(R u121 Z2939 121),(R Z7070 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4352,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1367,(R (R (R (R Z5363 u42 42) u90 90) u103 103) u106 106),Z1367,Z1367⟩,⟨(R u48 Z2406 48),Z6170,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7394 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4578 u42 42) u106 106),Z535,Z535⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6498,Z2674,Z2674⟩,⟨Z3528,(R (R Z7604 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5088 u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,Z5697,Z1935,Z1935⟩,⟨(R u53 Z2762 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3783,Z7837,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5268 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z7122,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4398 u93 93),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1398,(R Z5389 u90 90),Z1398,Z1398⟩,⟨(R u48 Z2461 48),(R Z6304 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3323,(R Z7432 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z581 68),Z4628,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1782,(R (R (R (R Z5532 u42 42) u93 93) u103 103) u106 106),Z1782,Z1782⟩,⟨Z2703,Z6646,Z2703,Z2703⟩,⟨Z3577,Z7674,Z3577,Z3577⟩⟩,⟨⟨Z938,(R (R Z5136 u86 86) u126 126),Z938,Z938⟩,⟨Z1966,(R Z5724 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1208 u32 32),Z5298,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2278,Z5982,Z2278,Z2278⟩,⟨(R u121 Z3038 121),(R Z7191 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4506 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,(R Z7475 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4692,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u4 Z1828 4),(R Z5556 u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3639,(R (R Z7732 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5163 u86 86) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,(R (R Z5756 u42 42) u106 106),Z2001,Z2001⟩,⟨Z2895,Z6964,Z2895,Z2895⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4309 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1302,(R (R (R Z5317 u42 42) u90 90) u106 106),Z1302,Z1302⟩,⟨Z2342,Z6078,Z2342,Z2342⟩,⟨(R Z3099 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4552 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u79 Z1596 79),(R Z5461 u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2635,Z6434,Z2635,Z2635⟩,⟨Z3428,(R (R Z7538 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z748 79),(R Z4732 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1864 68),(R Z5654 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z6752,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3727,(R (R Z7814 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5193 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2072,(R (R Z5779 u42 42) u106 106),Z2072,Z2072⟩,⟨(R u57 Z2920 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4173 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z5248 u42 42) u106 106),Z1134,Z1134⟩,⟨Z2207,Z5824,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z7078 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4364 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1378,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1378,Z1378⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨(R Z3232 u64 64),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4582 u42 42) u106 106) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1735,Z5487,Z1735,Z1735⟩,⟨Z2684,Z6526,Z2684,Z2684⟩,⟨Z3538,(R (R Z7622 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z864,(R Z5099 u86 86),Z864,Z864⟩,⟨Z1945,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1945,Z1945⟩,⟨(R u117 Z2785 117),Z6850,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,Z7843,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4214 u42 42) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,(R (R Z5273 u42 42) u106 106),Z1178,Z1178⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1410,(R Z5396 u90 90),Z1410,Z1410⟩,⟨(R u48 Z2469 48),(R Z6320 u80 80),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3337,(R Z7442 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z595 u80 80),(R Z4642 u126 126),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1790,(R (R Z5538 u93 93) u103 103),Z1790,Z1790⟩,⟨Z2707,Z6654,Z2707,Z2707⟩,⟨Z3589,(R (R Z7684 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z952,(R (R Z5145 u86 86) u103 103),Z952,Z952⟩,⟨Z1973,(R Z5731 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2845 117),(R Z6902 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4258 u90 90) u93 93),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1217 96),Z5302,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2292 u106 106),Z6006,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3052,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,(R (R Z5429 u93 93) u126 126),Z1564,Z1564⟩,⟨Z2582,Z6366,Z2582,Z2582⟩,⟨Z3386,(R Z7480 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4700,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u4 Z1836 4),(R Z5563 u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z6716 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,(R (R Z7786 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5170 u86 86) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u48 Z2032 48),(R (R Z5760 u42 42) u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2904,(R (R Z6970 u64 64) u128 128),Z2904,Z2904⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4316 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1312,(R Z5326 u90 90),Z1312,Z1312⟩,⟨Z2347,(R Z6110 u80 80),Z2347,Z2347⟩,⟨(R Z3103 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4556 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5465 u42 42) u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩,⟨Z3446,Z7552,Z3446,Z3446⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R (R Z5063 u42 42) u86 86) u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u53 Z1885 53),(R (R Z5663 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,Z7821,Z3738,Z3738⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5200 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z5783 u42 42) u106 106),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2927 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4182 u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,(R Z5259 u103 103),Z1151,Z1151⟩,⟨Z2214,(R Z5833 u126 126),Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4378 u93 93) u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1389,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1389,Z1389⟩,⟨(R u79 Z2440 79),(R (R Z6232 u64 64) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3237,(R Z7417 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4587 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1750,Z5502,Z1750,Z1750⟩,⟨Z2692,Z6577,Z2692,Z2692⟩,⟨Z3548,(R (R Z7632 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z887,(R (R Z5106 u86 86) u93 93),Z887,Z887⟩,⟨Z1949,(R (R (R Z5714 u42 42) u103 103) u106 106),Z1949,Z1949⟩,⟨(R u53 Z2809 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3801,(R (R Z7850 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4234,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨Z2242,(R Z5872 u126 126),Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4418 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1425 96),(R Z5411 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6326 u80 80),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3353,(R Z7458 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4647,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1814 u103 103),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2714,(R (R Z6672 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3596,(R (R Z7704 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z964,(R (R (R Z5149 u42 42) u86 86) u106 106),Z964,Z964⟩,⟨Z1982,(R (R Z5745 u103 103) u126 126),Z1982,Z1982⟩,⟨Z2878,(R Z6934 u80 80),Z2878,Z2878⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1231 u86 86),Z5306,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2302,Z6020,Z2302,Z2302⟩,⟨(R Z3075 u64 64),Z7234,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4536 u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5452 u126 126),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2607,Z6386,Z2607,Z2607⟩,⟨Z3415,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4714 u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u68 Z1851 68),(R (R Z5575 u93 93) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6732,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3683,(R (R Z7795 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨(R u68 Z999 68),(R Z5183 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u48 Z2039 48),(R (R Z5765 u42 42) u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2909 u128 128),Z6978,(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3879⟩⟩,⟨⟨⟨Z175,(R Z4328 u103 103),Z175,Z175⟩,⟨Z1346,(R (R Z5334 u90 90) u93 93),Z1346,Z1346⟩,⟨Z2356,Z6142,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7331 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4567 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5470 u42 42) u106 106),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2663,Z6471,Z2663,Z2663⟩,⟨Z3472,(R (R Z7563 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5070 u86 86),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u117 Z1905 117),(R (R Z5668 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6790 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3758,Z7827,Z3758,Z3758⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5207 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R (R Z5787 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4125 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4146 u86 86) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),Z5219,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z5795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4340,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1363,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1363,Z1363⟩,⟨(R u48 Z2402 48),Z6162,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3175,(R (R Z7382 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4573 u42 42) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1692 65),Z5478,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6486,Z2670,Z2670⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5084 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1929,Z5676,Z1929,Z1929⟩,⟨(R u53 Z2759 53),Z6823,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,Z7834,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5265 u103 103),Z1161,Z1161⟩,⟨Z2221,(R Z5855 u126 126),Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7114,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1394,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1394,Z1394⟩,⟨(R u48 Z2456 48),(R Z6298 u80 80),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3263,(R Z7428 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z566 4),Z4612,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1765,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1765,Z1765⟩,⟨Z2699,(R (R Z6626 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3570,Z7662,Z3570,Z3570⟩⟩,⟨⟨Z917,(R (R Z5114 u86 86) u93 93),Z917,Z917⟩,⟨Z1963,(R Z5720 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6878,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4244,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1198,Z5288,Z1198,Z1198⟩,⟨(R u48 Z2261 48),(R Z5970 u80 80),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z3029 121),Z7182,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4476 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1444 u90 90),(R (R Z5417 u90 90) u126 126),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6342 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,(R Z7472 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z638 79),Z4684,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1822 4),(R (R (R (R Z5549 u42 42) u93 93) u106 106) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩,⟨⟨Z970,(R (R (R (R Z5155 u42 42) u86 86) u106 106) u126 126),Z970,Z970⟩,⟨Z1995,(R Z5751 u103 103),Z1995,Z1995⟩,⟨(R Z2885 u64 64),Z6947,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4297 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1276 121),(R Z5312 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2322,Z6054,Z2322,Z2322⟩,⟨Z3093,Z7261,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4546 u103 103) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5458 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,⟨Z3424,(R (R Z7511 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z745 79),(R Z4729 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1860 68),(R Z5585 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6742,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3719,Z7805,Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5189 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u48 Z2050 48),(R (R Z5776 u42 42) u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2917 57),Z7005,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4160 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R (R Z5233 u93 93) u126 126),Z1129,Z1129⟩,⟨Z2196,(R Z5812 u126 126),Z2196,Z2196⟩,⟨(R u121 Z2940 121),(R Z7071 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4356,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1372,(R (R Z5365 u90 90) u103 103),Z1372,Z1372⟩,⟨(R u48 Z2407 48),Z6178,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7396 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4579 u42 42) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1706,Z5484,Z1706,Z1706⟩,⟨Z2677,Z6509,Z2677,Z2677⟩,⟨Z3530,(R (R Z7617 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z5703 u126 126),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6833,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3784,(R (R Z7839 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨Z1174,(R (R Z5269 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2233,Z5861,Z2233,Z2233⟩,⟨(R u57 Z3001 57),Z7123,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z334,(R Z4402 u93 93),Z334,Z334⟩,⟨Z1403,(R Z5392 u90 90),Z1403,Z1403⟩,⟨(R u48 Z2463 48),(R Z6308 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3327,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z586 68),Z4632,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1787,(R (R Z5533 u93 93) u103 103),Z1787,Z1787⟩,⟨Z2704,(R (R Z6650 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3583,(R (R Z7677 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z940,(R (R (R (R Z5138 u42 42) u86 86) u103 103) u106 106),Z940,Z940⟩,⟨Z1968,(R Z5728 u103 103),Z1968,Z1968⟩,⟨(R u117 Z2834 117),Z6889,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4252,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1213 96),Z5299,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5986,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 Z3039 121),(R Z7193 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4510,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1472 u30 30),(R Z5423 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6350,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R Z7476 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z685 78),Z4694,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1831 4),(R (R Z5557 u93 93) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R (R Z7781 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z980 4),(R Z5164 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2003,(R (R Z5757 u42 42) u106 106),Z2003,Z2003⟩,⟨Z2897,Z6965,Z2897,Z2897⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4310 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1308,(R Z5322 u90 90),Z1308,Z1308⟩,⟨Z2344,Z6094,Z2344,Z2344⟩,⟨(R Z3100 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4553 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R (R Z5462 u103 103) u126 126),Z1597,Z1597⟩,⟨Z2639,Z6442,Z2639,Z2639⟩,⟨Z3430,Z7540,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5057 u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z5657 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6758,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R (R Z7817 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5197 u90 90) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5780 u42 42) u106 106),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2921 57),Z7018,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z3935 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4174 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z5256 u126 126),Z1135,Z1135⟩,⟨Z2210,Z5827,Z2210,Z2210⟩,⟨(R u121 Z2944 121),(R Z7079 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z251,Z4366,Z251,Z251⟩,⟨Z1381,(R (R Z5372 u90 90) u103 103),Z1381,Z1381⟩,⟨Z2415,Z6218,Z2415,Z2415⟩,⟨(R Z3233 u64 64),(R Z7412 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4583 u42 42) u106 106) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1736 u42 42),Z5494,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2689,(R (R Z6530 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3540,(R (R Z7626 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z875,(R (R Z5100 u86 86) u126 126),Z875,Z875⟩,⟨Z1946,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1946,Z1946⟩,⟨Z2806,(R (R Z6855 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3794,(R (R Z7845 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4220,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,(R (R Z5274 u42 42) u106 106),Z1179,Z1179⟩,⟨Z2239,(R Z5866 u126 126),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4412 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1415 u32 32),(R Z5404 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2472 48),(R Z6322 u80 80),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3341,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4644 u126 126),Z599,Z599⟩,⟨Z1799,(R (R Z5539 u93 93) u103 103),Z1799,Z1799⟩,⟨Z2709,Z6658,Z2709,Z2709⟩,⟨Z3591,(R (R Z7686 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z954,(R (R (R Z5146 u86 86) u103 103) u126 126),Z954,Z954⟩,⟨Z1974,(R (R Z5741 u103 103) u126 126),Z1974,Z1974⟩,⟨(R u117 Z2847 117),Z6905,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4270 u90 90) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1218,Z5303,Z1218,Z1218⟩,⟨(R Z2293 u112 112),Z6010,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3072,Z7220,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z392 1),(R Z4520 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z5430 u93 93),Z1566,Z1566⟩,⟨Z2585,Z6368,Z2585,Z2585⟩,⟨Z3388,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4702 u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u4 Z1837 4),(R (R Z5564 u93 93) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6719,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩,⟨⟨(R u4 Z987 4),(R Z5171 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2033,(R (R Z5762 u42 42) u106 106),Z2033,Z2033⟩,⟨(R Z2906 u128 128),Z6971,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4325 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1313 u30 30),(R (R (R Z5329 u90 90) u93 93) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2348,(R Z6112 u80 80),Z2348,Z2348⟩,⟨(R Z3104 u128 128),(R Z7295 u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4558 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5467 u42 42) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2660,Z6458,Z2660,Z2660⟩,⟨Z3469,(R (R Z7556 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5064 u86 86),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u53 Z1888 53),(R (R Z5664 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R Z6781 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,(R (R Z7822 u64 64) u128 128),Z3739,Z3739⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5202 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z5784 u42 42) u106 106) u126 126),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2928 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3966 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u86 86) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R Z5260 u103 103),Z1155,Z1155⟩,⟨Z2215,(R Z5835 u126 126),Z2215,Z2215⟩,⟨(R u57 Z2948 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4379 u93 93) u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1390,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1390,Z1390⟩,⟨(R u79 Z2443 79),Z6286,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3258 u128 128),(R Z7421 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4588 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R Z5504 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2693,Z6594,Z2693,Z2693⟩,⟨Z3550,(R (R Z7642 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5107 u86 86) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1950,(R (R (R (R Z5715 u42 42) u103 103) u106 106) u126 126),Z1950,Z1950⟩,⟨(R u53 Z2810 53),Z6869,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3803,(R (R Z7851 u64 64) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4236,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1185,Z5280,Z1185,Z1185⟩,⟨(R u48 Z2247 48),Z5954,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3015 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4419 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1426 96),(R (R Z5413 u90 90) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6330 u80 80),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3355,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4648,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1815,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1815,Z1815⟩,⟨Z2715,Z6674,Z2715,Z2715⟩,⟨Z3606,(R (R Z7711 u64 64) u128 128),Z3606,Z3606⟩⟩,⟨⟨Z966,(R (R (R Z5151 u42 42) u86 86) u106 106),Z966,Z966⟩,⟨Z1984,(R Z5746 u103 103),Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R Z6940 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4284 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,(R Z5308 u126 126),Z1235,Z1235⟩,⟨Z2316,Z6022,Z2316,Z2316⟩,⟨Z3086,(R (R Z7237 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z415 65),(R Z4538 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5453,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2608,Z6390,Z2608,Z2608⟩,⟨Z3417,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4716 u126 126),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u68 Z1853 68),(R Z5576 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6733 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3684,(R (R Z7796 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5184 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2042,(R (R (R Z5766 u42 42) u106 106) u126 126),Z2042,Z2042⟩,⟨(R Z2910 u128 128),Z6980,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4330 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1347,(R (R Z5336 u90 90) u93 93),Z1347,Z1347⟩,⟨(R u48 Z2362 48),Z6145,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4568 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1659,(R (R (R Z5471 u42 42) u106 106) u126 126),Z1659,Z1659⟩,⟨Z2665,Z6474,Z2665,Z2665⟩,⟨Z3486,(R (R Z7565 u64 64) u128 128),Z3486,Z3486⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5071 u86 86) u126 126),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u117 Z1907 117),(R (R Z5669 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3759,(R (R Z7829 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z5210,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2102 57),(R (R (R Z5788 u42 42) u106 106) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4126 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R Z5220 u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5805 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7062,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4346,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1364,(R Z5359 u90 90),Z1364,Z1364⟩,⟨(R u48 Z2403 48),(R (R Z6166 u64 64) u128 128),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3179 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4574 u42 42) u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u65 Z1694 65),(R Z5479 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R (R Z6490 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3505,(R (R Z7587 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z5686,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6825,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3778,Z7835,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R (R Z5266 u103 103) u126 126),Z1163,Z1163⟩,⟨Z2222,Z5856,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4388 u93 93),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1396,(R Z5386 u90 90),Z1396,Z1396⟩,⟨(R u48 Z2458 48),(R Z6300 u80 80),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3317,(R Z7430 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4616 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1770,(R (R Z5530 u93 93) u126 126),Z1770,Z1770⟩,⟨Z2700,(R (R Z6628 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3574,(R (R Z7666 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z928,(R (R (R Z5128 u42 42) u86 86) u106 106),Z928,Z928⟩,⟨Z1964,(R Z5721 u103 103),Z1964,Z1964⟩,⟨(R u53 Z2821 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4246 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),Z5289,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u42 42),Z5974,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3036 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4490,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1469 u30 30),(R Z5419 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z640 79),(R Z4688 u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1825 4),(R (R (R Z5550 u42 42) u93 93) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z6690,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R (R Z7729 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1998,(R (R Z5752 u103 103) u126 126),Z1998,Z1998⟩,⟨Z2891,Z6957,Z2891,Z2891⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4302 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1277 121),(R Z5315 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6074,Z2323,Z2323⟩,⟨Z3094,(R (R Z7264 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4547 u103 103) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1588 96),(R Z5459 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩,⟨Z3425,Z7513,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z746 79),(R Z4730 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1862 68),(R (R Z5586 u93 93) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z6745,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3721,(R (R Z7807 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5190 u86 86) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2053,(R (R (R Z5777 u42 42) u106 106) u126 126),Z2053,Z2053⟩,⟨(R u57 Z2918 57),Z7007,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4166 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R Z5234 u93 93),Z1130,Z1130⟩,⟨Z2198,(R Z5816 u126 126),Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z7073 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z225,Z4360,Z225,Z225⟩,⟨Z1373,(R (R Z5367 u90 90) u103 103),Z1373,Z1373⟩,⟨(R u48 Z2409 48),Z6182,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3183 u30 30),(R (R Z7397 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z543,(R (R Z4580 u42 42) u106 106),Z543,Z543⟩,⟨Z1712,Z5485,Z1712,Z1712⟩,⟨Z2678,Z6518,Z2678,Z2678⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z5093 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,Z5704,Z1939,Z1939⟩,⟨(R u117 Z2780 117),Z6836,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3786,(R (R Z7841 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4210 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,(R (R Z5271 u42 42) u106 106),Z1176,Z1176⟩,⟨Z2236,(R Z5862 u126 126),Z2236,Z2236⟩,⟨(R u57 Z3002 57),Z7124,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4406 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,(R Z5393 u90 90),Z1404,Z1404⟩,⟨(R u48 Z2465 48),(R Z6314 u80 80),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,(R Z7435 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),Z4636,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1788,(R (R Z5534 u93 93) u103 103),Z1788,Z1788⟩,⟨Z2705,(R (R Z6652 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3585,(R (R Z7681 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z941,(R (R Z5140 u86 86) u103 103),Z941,Z941⟩,⟨Z1971,(R Z5729 u103 103),Z1971,Z1971⟩,⟨(R u117 Z2836 117),Z6899,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1215,Z5300,Z1215,Z1215⟩,⟨(R (R Z2290 u106 106) u112 112),Z5994,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z3040 121),(R Z7197 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4513 u42 42) u103 103) u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1473,(R Z5427 u93 93),Z1473,Z1473⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3384,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4696,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1833 4),(R Z5558 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3642,Z7782,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z982 4),(R Z5168 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2030,(R (R Z5758 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2898,Z6967,Z2898,Z2898⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4312 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1310 u30 30),(R Z5323 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2345,(R (R Z6098 u64 64) u128 128),Z2345,Z2345⟩,⟨(R Z3101 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4554 u42 42) u106 106),Z436,Z436⟩,⟨(R u79 Z1598 79),(R Z5463 u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2649,(R (R Z6446 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3441,Z7542,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5059 u86 86) u93 93),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u53 Z1874 53),(R (R Z5661 u103 103) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,Z7818,Z3735,Z3735⟩⟩,⟨⟨Z1023,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1023,Z1023⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R (R Z5781 u42 42) u106 106) u126 126),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2922 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨Z2212,Z5829,Z2212,Z2212⟩,⟨(R u121 Z2945 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4368,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1387,(R (R (R Z5373 u42 42) u90 90) u106 106),Z1387,Z1387⟩,⟨Z2418,Z6226,Z2418,Z2418⟩,⟨(R Z3234 u64 64),(R Z7414 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4584 u42 42) u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1738 u42 42),Z5500,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2690,(R (R Z6532 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3545,(R (R Z7629 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z882,(R (R (R Z5104 u86 86) u93 93) u103 103),Z882,Z882⟩,⟨Z1947,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z6860,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3795,(R (R Z7847 u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4224,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,(R (R (R Z5275 u42 42) u106 106) u126 126),Z1180,Z1180⟩,⟨Z2240,Z5867,Z2240,Z2240⟩,⟨(R u57 Z3012 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4414 u93 93) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1419 u32 32),(R (R Z5406 u90 90) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6324 u80 80),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3351,(R Z7455 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z619,Z4645,Z619,Z619⟩,⟨Z1805,(R (R (R Z5540 u93 93) u103 103) u126 126),Z1805,Z1805⟩,⟨Z2710,Z6661,Z2710,Z2710⟩,⟨Z3593,(R (R Z7687 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z956,(R (R Z5147 u86 86) u103 103),Z956,Z956⟩,⟨Z1975,(R Z5742 u103 103),Z1975,Z1975⟩,⟨(R Z2857 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4272 u90 90) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1226 96),Z5304,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6014,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3073 u64 64),Z7223,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4530 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1568,(R (R Z5444 u42 42) u106 106),Z1568,Z1568⟩,⟨Z2601,Z6374,Z2601,Z2601⟩,⟨Z3412,(R Z7483 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),(R Z4704 u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1838 4),(R Z5565 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3675,(R (R Z7790 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z989 4),(R Z5179 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2036,(R (R Z5763 u42 42) u106 106),Z2036,Z2036⟩,⟨(R Z2907 u128 128),Z6974,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4326 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1341,(R (R (R (R Z5330 u42 42) u90 90) u93 93) u106 106),Z1341,Z1341⟩,⟨(R u48 Z2350 48),Z6114,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3105,(R Z7304 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4560 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1637 96),(R (R Z5468 u42 42) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2661,Z6469,Z2661,Z2661⟩,⟨Z3470,(R (R Z7560 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5065 u86 86),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u53 Z1891 53),(R (R Z5666 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),(R Z6787 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,Z7825,Z3741,Z3741⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5203 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2082 u112 112),(R (R Z5785 u42 42) u106 106),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2929 57),Z7031,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4186 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1156,(R Z5262 u103 103),Z1156,Z1156⟩,⟨Z2216,Z5836,Z2216,Z2216⟩,⟨(R u57 Z2950 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z281,(R (R Z4380 u93 93) u103 103),Z281,Z281⟩,⟨Z1391,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1391,Z1391⟩,⟨(R u79 Z2446 79),(R (R Z6290 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3259 u128 128),(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4592,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R Z5506 u126 126),Z1761,Z1761⟩,⟨Z2694,(R (R Z6598 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3563,Z7656,Z3563,Z3563⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5111 u86 86) u93 93),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1952,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,(R (R Z7852 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,Z4238,Z88,Z88⟩,⟨Z1186,Z5281,Z1186,Z1186⟩,⟨(R u48 Z2248 48),Z5958,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3026 121),(R (R Z7169 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4470 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1427 96),(R Z5414 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2507,(R Z6334 u80 80),Z2507,Z2507⟩,⟨Z3357,(R Z7461 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4674,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1816 u103 103),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2716,Z6682,Z2716,Z2716⟩,⟨Z3613,(R (R Z7717 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z967,(R (R (R Z5152 u42 42) u86 86) u106 106),Z967,Z967⟩,⟨Z1986,(R (R Z5748 u103 103) u126 126),Z1986,Z1986⟩,⟨(R Z2881 u64 64),(R Z6942 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4290 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),Z5309,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,(R (R Z6026 u64 64) u128 128),Z2318,Z2318⟩,⟨Z3087,Z7243,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z418 65),(R Z4540 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1584 96),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3418,Z7494,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),Z4720,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1854 68),(R (R Z5582 u93 93) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z6734,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3686,Z7797,Z3686,Z3686⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5185 u86 86) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 Z2044 48),(R (R Z5767 u42 42) u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2911 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4332 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1348,(R (R (R Z5338 u90 90) u93 93) u126 126),Z1348,Z1348⟩,⟨(R u78 Z2383 78),Z6150,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z517,(R (R Z4569 u42 42) u106 106),Z517,Z517⟩,⟨(R u1 Z1663 1),(R (R Z5472 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6478,Z2666,Z2666⟩,⟨Z3495,(R (R Z7566 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z5072 u86 86),Z811,Z811⟩,⟨(R u117 Z1914 117),(R (R (R Z5670 u42 42) u106 106) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6800,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3761,(R (R Z7831 u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨Z1079,(R (R Z5212 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5790,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z7038 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4130 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26149 ok26149)
