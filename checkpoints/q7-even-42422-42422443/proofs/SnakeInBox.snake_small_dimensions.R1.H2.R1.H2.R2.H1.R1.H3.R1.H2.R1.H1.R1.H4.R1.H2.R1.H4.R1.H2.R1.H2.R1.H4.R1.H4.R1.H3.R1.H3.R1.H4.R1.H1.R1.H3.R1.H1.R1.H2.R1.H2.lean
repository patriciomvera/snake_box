import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s30138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 52228882915351) (lf 9150611968144450551838) (lf 52228882915351) (lf 52228882915351)) (node (lf 1116994424628641944) (lf 1130525564072607792) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 999917878962176150) (lf 7010591498306157215776) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 1253521) (lf 3440941) (lf 1253521) (lf 1253521)) (node (lf 8412490009117514285188) (lf 113262180548666) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107697) (lf 7231817308207136849932) (lf 4094107697) (lf 4094107697)) (node (lf 1144036915530023070) (lf 7305793459875714990136) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 14027071633) (lf 3440987) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511117) (lf 136354877866086) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 8560117990604973473806) (lf 5302231115) (lf 5302231115)) (lf 811083)) (node (node (lf 14563877015) (lf 1144016568994218042) (lf 14563877015) (lf 14563877015)) (node (lf 93091568025198314593337364) (lf 1044959918052671508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 7305703369191469744150) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586))) (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 105014166282383) (lf 119858310889516) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094124085) (lf 936852083230507068) (lf 4094124085) (lf 4094124085)) (node (lf 136354006221012) (lf 6789194542823244169252) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 13624369291) (lf 3440955) (lf 13624369291) (lf 13624369291)) (node (lf 1384489) (lf 119860458373196) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 8191147079233580695564) (lf 14161584323) (lf 14161584323)) (lf 130307766132901)) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243151) (lf 9372081032898448162936) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 6789122476433113088020) (lf 1679437) (lf 1679437)) (lf 1663147)) (node (node (lf 10404369013426299748362) (lf 15301927012) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 31339772796951) (lf 1022413882771505178) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839151171) (lf 8560226081394077073430) (lf 5839151171) (lf 5839151171)) (lf 8121147495))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 8191210140627843104910) (lf 116560312827956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971885) (lf 1044959921273897028) (lf 139100905971885) (lf 139100905971885)) (node (lf 1794261) (lf 6936804530807277813808) (lf 1794261) (lf 1794261))) (node (node (lf 43432789794827) (lf 3162439) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524453) (lf 9150611994532729618510) (lf 12416524453) (lf 12416524453)) (node (lf 954875284410613892) (lf 7010438366023221690382) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3391859) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 1022431474018287628) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886822541) (lf 8560117993903508357140) (lf 130305886822541) (lf 130305886822541)) (lf 16980484269)) (node (node (lf 12684894363) (lf 1144039658604183652) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091735) (lf 1022431475360464928) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308434414017740820) (lf 7305703371390492999706) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712007864))) (node (node (node (lf 204805) (lf 3293473) (lf 204805) (lf 204805)) (node (lf 12013854883) (lf 9371873831031705026614) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 6493920523659648335884) (lf 17114325179) (lf 17114325179)) (node (lf 52232641437727) (lf 7305793455477668479024) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 3288473615) (lf 3342673) (lf 3288473615) (lf 3288473615)) (node (lf 26941055131661) (lf 8486529212276024311894) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044291) (lf 7010483402019495477262) (lf 127008023044291) (lf 127008023044291)) (lf 108807751488355205353373736)) (node (node (lf 7896026205551489900678) (lf 3408255) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170915) (lf 1022425976594284558) (lf 12148170915) (lf 12148170915)) (node (lf 131406606508239) (lf 6936696430122569564182) (lf 131406606508239) (lf 131406606508239)) (lf 7584210993)) (node (node (lf 1548437) (lf 9297996769550045495326) (lf 1548437) (lf 1548437)) (node (lf 3825655833) (lf 1022421580158320678) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 6493992592248802672672) (lf 48934106488855) (lf 48934106488855)) (lf 8523604031)))) (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 34636696838159) (lf 98967589650476) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665770) (lf 1022421581366280248) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 7674692299359418548256) (lf 1777753) (lf 1777753))) (node (node (lf 1138699) (lf 3424565) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 499761) (lf 6493974566855176880140) (lf 499761) (lf 499761)) (node (lf 811075) (lf 8191237178713918963774) (lf 811075) (lf 811075))) (node (node (lf 1543675923) (lf 3162463) (lf 1543675923) (lf 1543675923)) (node (lf 130304812884133) (lf 16912449648) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107521091) (lf 7969930266636251168782) (lf 6107521091) (lf 6107521091)) (lf 1958125)) (node (node (lf 12416458905) (lf 1144027563506122759) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740181) (lf 1022418280549646358) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396576851988690042896) (lf 8560081966206000955414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1859795))) (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 105014032031895) (lf 138550008840236) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860085) (lf 1022439173821022268) (lf 68723570860085) (lf 68723570860085)) (node (lf 136354006204568) (lf 7305739405685070168100) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 9887797105876965343236) (lf 3350935) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7046766631) (lf 136353133035596) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8560117989505461846028) (lf 1613893) (lf 1613893)) (lf 1062977070778040484)) (node (node (lf 10182836929063844724740) (lf 3228009) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11476983951) (lf 1022399588180606988) (lf 11476983951) (lf 11476983951)) (node (lf 14027432139) (lf 6493992585651732906004) (lf 14027432139) (lf 14027432139)) (lf 7584194637)) (node (node (lf 14698143899) (lf 1089648) (lf 14698143899) (lf 14698143899)) (node (lf 31339772698647) (lf 1022439171539320858) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698586323) (lf 6493974574551758274586) (lf 14698586323) (lf 14698586323)) (lf 7986798679))) (node (node (node (lf 1613957) (lf 3293463) (lf 1613957) (lf 1613957)) (node (lf 2214846489) (lf 125356405981236) (lf 2214846489) (lf 2214846489)) (node (lf 1564735) (lf 1130525566220091472) (lf 1564735) (lf 1564735)) (node (lf 1745101) (lf 8191183127821809025072) (lf 1745101) (lf 1745101))) (node (node (lf 9961593097067841052678) (lf 3293511) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 15637881001) (lf 125358553464916) (lf 15637881001) (lf 15637881001)) (node (lf 1026937276964839556) (lf 8559964868217642598414) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1071983720075411622)) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703057) (lf 1022398488803180558) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 8560226080294565445652) (lf 44535523106831) (lf 44535523106831)) (lf 7584211047)) (node (node (lf 1269909) (lf 6641602572536254922782) (lf 1269909) (lf 1269909)) (node (lf 100617327796375) (lf 1022418281489170468) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916741) (lf 8560081968405024210970) (lf 14295916741) (lf 14295916741)) (lf 1040507))) (node (node (node (lf 335889) (lf 3178789) (lf 335889) (lf 335889)) (node (lf 55528357437477) (lf 136351656640566) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551833759) (lf 5682272791614206427148) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099727) (lf 7674737344151785357360) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5435957261) (lf 3490133) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 8560009904213916385294) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136904835899561)) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 1044959917650018318) (lf 12282388627) (lf 12282388627)) (node (lf 122609439694991) (lf 7674566193072293806102) (lf 122609439694991) (lf 122609439694991)) (lf 7583965233)) (node (node (lf 18144022454295) (lf 113260301500446) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639529) (lf 1022435873809694758) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038389123694614) (lf 6494001599448057430048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204511707326)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 86441664369572614550765582) (lf 9371765739143089799212) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 94905178124557991190806554) (lf 1044959920468590648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900403601495457816) (lf 7305793446681575456800) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 9597722763) (lf 3408183) (lf 9597722763) (lf 9597722763)) (node (lf 10847144904496058220550) (lf 138550948364346) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 466977) (lf 8560009903114404757516) (lf 466977) (lf 466977)) (node (lf 1859779) (lf 8560181070686570725444) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 139654889193596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 7969669061156398088212) (lf 14698520779) (lf 14698520779)) (lf 1941675)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 1022424877619511318) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027440332) (lf 7674692293861860409366) (lf 14027440332) (lf 14027440332)) (lf 8121131093))) (node (node (node (lf 1597579) (lf 3293455) (lf 1597579) (lf 1597579)) (node (lf 122608365592731) (lf 9372080991117006307372) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389107757) (lf 1022431477373730878) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844702937114) (lf 8191210142822503530532) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 9731940491) (lf 3424579) (lf 9731940491) (lf 9731940491)) (node (lf 3825606697) (lf 116562057658446) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 8560226075896518934540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 65427989127207)) (node (node (lf 10182981059645284720644) (lf 3359083) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16040583311) (lf 1022408384273760268) (lf 16040583311) (lf 16040583311)) (node (lf 14027432133) (lf 6936768486617095995412) (lf 14027432133) (lf 14027432133)) (lf 7315693613)) (node (node (lf 14698111115) (lf 16912523388) (lf 14698111115) (lf 14698111115)) (node (lf 93694038668630720082395158) (lf 1022408385615937568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134467) (lf 7674566195271317061658) (lf 14430134467) (lf 14430134467)) (lf 2039929))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 10805829777) (lf 139650057355316) (lf 10805829777) (lf 10805829777)) (node (lf 4228309023) (lf 1044959923018727518) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 7305757426680649449520) (lf 1826911) (lf 1826911))) (node (node (lf 13892722831) (lf 3490125) (lf 13892722831) (lf 13892722831)) (node (lf 11611234467) (lf 139652204838996) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 6789095451536813932558) (lf 56630687948871) (lf 56630687948871)) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318323159184) (lf 1022407284896333838) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 7010456384819777716246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735119)) (node (node (lf 10805747853) (lf 9371720695450234617886) (lf 10805747853) (lf 10805747853)) (node (lf 828762948696850582) (lf 1022424878559035428) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311307415701) (lf 7674701303260138422298) (lf 119311307415701) (lf 119311307415701)) (lf 2089211))) (node (node (node (lf 598057) (lf 3309861) (lf 598057) (lf 598057)) (node (lf 88255274378863047984037892) (lf 9150611981338590085174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228358193) (lf 7305586270103599759372) (lf 4228358193) (lf 4228358193)) (node (lf 140202699612319) (lf 8560226095687728234544) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9731956877) (lf 3178841) (lf 9731956877) (lf 9731956877)) (node (lf 90673421238059478307651620) (lf 139652607492186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 6789194530728616263694) (lf 5973286983) (lf 5973286983)) (lf 136355080093864)) (node (node (lf 3825410069) (lf 1144008872278605868) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 1022413882368851988) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 6493992586751244533782) (lf 131406606491791) (lf 131406606491791)) (lf 958547)) (node (node (lf 18144022421519) (lf 8412679154799943008286) (lf 18144022421519) (lf 18144022421519)) (node (lf 136901614297257) (lf 846773493613166640) (lf 136901614297257) (lf 136901614297257)) (node (lf 122610110881991) (lf 7010555469509138186272) (lf 122610110881991) (lf 122610110881991)) (lf 1040509)))) (node (node (node (node (lf 548899) (lf 3260681) (lf 548899) (lf 548899)) (node (lf 122606352326811) (lf 9298077842039919706156) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227824150619963546) (lf 882808887701962812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043093) (lf 8191291205416773091360) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 10403045515) (lf 3277113) (lf 10403045515) (lf 10403045515)) (node (lf 12282290339) (lf 9372080998813587701818) (lf 12282290339) (lf 12282290339)) (node (lf 4765294659) (lf 6936768482219049484300) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304280644)) (node (node (lf 12013723795) (lf 3506533) (lf 12013723795) (lf 12013723795)) (node (lf 12819243179) (lf 9372063007504822370404) (lf 12819243179) (lf 12819243179)) (node (lf 13893197963) (lf 6789095454835348815892) (lf 13893197963) (lf 13893197963)) (lf 1958059)) (node (node (lf 10404224882845061103626) (lf 1144031961552699399) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 828761849185206420) (lf 1044959918186889238) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027423888) (lf 7674728322658879438870) (lf 14027423888) (lf 14027423888)) (lf 8389566517))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122608365592719) (lf 9371783757939645825076) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1022425980218163268) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070923) (lf 8560081975002093977638) (lf 14967070923) (lf 14967070923))) (node (node (lf 13758734477) (lf 3227973) (lf 13758734477) (lf 13758734477)) (node (lf 11879653543) (lf 13825343566) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943860034904068) (lf 8559955861018387841038) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 108203214782563297027211302)) (node (node (lf 14295441557) (lf 3285391) (lf 14295441557) (lf 14295441557)) (node (lf 1071961176731369614) (lf 1022420478901846028) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14027432077) (lf 7969786154746709934100) (lf 14027432077) (lf 14027432077)) (lf 16980484325)) (node (node (lf 120407194820747) (lf 17046683655) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015777091763) (lf 846764697520144416) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972369429) (lf 6789194537325686030362) (lf 48933972369429) (lf 48933972369429)) (lf 8120901689))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 11208532131) (lf 9372062981116543303732) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672799) (lf 6493893502061884063756) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 8560136023695180660784) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1400971) (lf 14362214486) (lf 1400971) (lf 1400971)) (node (lf 98531217821735768226848774) (lf 8191048001141289992206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66527500738633)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 1022418280012775438) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300559) (lf 6051252714582900473878) (lf 114912858300559) (lf 114912858300559)) (lf 17114718415)) (node (node (lf 1319053) (lf 9371756724247253647390) (lf 1319053) (lf 1319053)) (node (lf 3825655861) (lf 1044959919126413348) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 8191291202118238208026) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050675347516))) (node (node (node (lf 1384583) (lf 3227943) (lf 1384583) (lf 1384583)) (node (lf 99517413531813) (lf 9372080996614564446262) (lf 99517413531813) (lf 99517413531813)) (node (lf 516153) (lf 6051225687487578062860) (lf 516153) (lf 516153)) (node (lf 140202699514015) (lf 8560136028093227171896) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10805715085) (lf 3293529) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 7674638246268285353998) (lf 7047028805) (lf 7047028805)) (lf 892971)) (node (node (lf 5973155865) (lf 1144013270459334708) (lf 5973155865) (lf 5973155865)) (node (lf 33538930286613) (lf 1022420479438716948) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297806) (lf 6789194535126662774806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974899)) (node (node (lf 52229017165839) (lf 136350046027806) (lf 52229017165839) (lf 52229017165839)) (node (lf 833265998702641304) (lf 1022424879364341808) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122609976631447) (lf 7969786161343779700768) (lf 122609976631447) (lf 122609976631447)) (lf 8389599345))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 34636696870927) (lf 9371972897029367824414) (lf 34636696870927) (lf 34636696870927)) (node (lf 1116994424494424216) (lf 1044959919931719728) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 972895731106496662) (lf 7674674284960909033504) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1384593) (lf 3457325) (lf 1384593) (lf 1384593)) (node (lf 8412526037914533249156) (lf 116560715481146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094107681) (lf 7674539165976971395084) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915261587614) (lf 8560226100085774745656) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 14027202705) (lf 3473755) (lf 14027202705) (lf 14027202705)) (node (lf 130304812916909) (lf 138553901154406) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996995) (lf 7674692289463813898254) (lf 5167996995) (lf 5167996995)) (lf 811051)) (node (node (lf 10805780629) (lf 963882479369502796) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025196665124454420) (lf 1130531059751780372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523155985) (lf 7674638250666331865110) (lf 44535523155985) (lf 44535523155985)) (lf 2056419))) (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 122606352326799) (lf 125355869110316) (lf 122606352326799) (lf 122606352326799)) (node (lf 4094124077) (lf 1022431477239513148) (lf 4094124077) (lf 4094124077)) (node (lf 119311374647448) (lf 6936768495413189017636) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2751782949) (lf 9298140910026889052236) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 8560081960708442816524) (lf 13624729795) (lf 13624729795)) (lf 128108474179749)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 16040583345) (lf 138001326563388) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 7231844334202947633172) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834)) (node (node (lf 10671579283) (lf 15435874309) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 846761398985261082) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586627) (lf 8560289131788860375062) (lf 6107586627) (lf 6107586627)) (lf 8121147447))) (node (node (node (lf 1155205) (lf 3211543) (lf 1155205) (lf 1155205)) (node (lf 8191210140627843072142) (lf 8412670159695316156468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091061) (lf 1022431477910601798) (lf 16980091061) (lf 16980091061)) (node (lf 1794253) (lf 7010591507102250238000) (lf 1794253) (lf 1794253))) (node (node (lf 9961376916589078724614) (lf 3211591) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15637749925) (lf 1144027563506401358) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878448541828) (lf 7231799294908138962958) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1071984270166999238)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288702993) (lf 1022435872064864268) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 7674692292762348781588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 1319067) (lf 1144040757645852679) (lf 1319067) (lf 1319067)) (node (lf 101717107859607) (lf 1044959918857977888) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368595) (lf 7674638252865355120666) (lf 14564368595) (lf 14564368595)) (lf 16711876792))) (node (node (node (lf 335877) (lf 3326241) (lf 335877) (lf 335877)) (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866527) (lf 6789068428839538032652) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418591) (lf 7674728336952530599984) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5435957263) (lf 3375445) (lf 5435957263) (lf 5435957263)) (node (lf 24741897609229) (lf 9150611998930776129622) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 7231844330904412749838) (lf 127008023109831) (lf 127008023109831)) (lf 136904835916005)) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 1022431474152505358) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945487) (lf 7010483406417541988374) (lf 122609573945487) (lf 122609573945487)) (lf 7584161873)) (node (node (lf 1548429) (lf 9371783745845017919518) (lf 1548429) (lf 1548429)) (node (lf 3825639465) (lf 1022424878693253158) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 6789140497428692369440) (lf 52232641372183) (lf 52232641372183)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 52228882882575) (lf 810742498443296812) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 1022424879901212728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 8560136014899087638560) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1006739467) (lf 3473717) (lf 1006739467) (lf 1006739467)) (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (node (lf 499745) (lf 6789122472035066576908) (lf 499745) (lf 499745)) (node (lf 811043) (lf 8191246185913173721150) (lf 811043) (lf 811043))) (node (node (lf 1812111379) (lf 3244383) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 17046683760) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521035) (lf 5903633724897170210836) (lf 6107521035) (lf 6107521035)) (lf 1941731)) (node (node (lf 14563942553) (lf 14228168788) (lf 14563942553) (lf 14563942553)) (node (lf 103915996995749) (lf 846759199962005526) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540187664) (lf 7674674279463350894614) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1859763))) (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 122606218076311) (lf 139649520484396) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860077) (lf 1044938474623098940) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 7674674287159932289060) (lf 1794139) (lf 1794139))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 138552156323916) (lf 3288670245) (lf 3288670245)) (node (lf 55531042021443) (lf 7674692288364302270476) (lf 55531042021443) (lf 55531042021443)) (lf 1044961022799544484)) (node (node (lf 10182981044251920580612) (lf 3260777) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819193999) (lf 1022401787203895308) (lf 12819193999) (lf 12819193999)) (node (lf 114912724082829) (lf 7674584206371291693076) (lf 114912724082829) (lf 114912724082829)) (lf 7584194605)) (node (node (lf 12550627475) (lf 917511) (lf 12550627475) (lf 12550627475)) (node (lf 65424767508503) (lf 1130525562596212762) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916739) (lf 6789122479731647971354) (lf 14295916739) (lf 14295916739)) (lf 7986798647))) (node (node (node (lf 122887) (lf 3326231) (lf 122887) (lf 122887)) (node (lf 2214846481) (lf 12080513076) (lf 2214846481) (lf 2214846481)) (node (lf 4228341815) (lf 1044949469739376720) (lf 4228341815) (lf 4228341815)) (node (lf 2072789) (lf 8560118009296671146032) (lf 2072789) (lf 2072789))) (node (node (lf 9731956875) (lf 3342663) (lf 9731956875) (lf 9731956875)) (node (lf 3020251171) (lf 14227996756) (lf 3020251171) (lf 3020251171)) (node (lf 1630279) (lf 5903651735997144842254) (lf 1630279) (lf 1630279)) (lf 1908841)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914660876304) (lf 1022399588314824718) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 61029271347279) (lf 5903651740395191353366) (lf 61029271347279) (lf 61029271347279)) (lf 7584211023)) (node (node (lf 12684845197) (lf 6862963501421172195358) (lf 12684845197) (lf 12684845197)) (node (lf 105015642742935) (lf 846766896543399972) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 7674674281662374150170) (lf 117112149942421) (lf 117112149942421)) (lf 1007707))) (node (node (node (lf 598033) (lf 3195173) (lf 598033) (lf 598033)) (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 5903633720499123699724) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612375) (lf 8191246178216592326704) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288604689) (lf 3424599) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350157) (lf 14630649946) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 6493992582353198022670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136355080093924)) (node (node (lf 3825410071) (lf 10604290078) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 1022401787740766228) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491847) (lf 7969714098252183502870) (lf 131406606491847) (lf 131406606491847)) (lf 111225344864161882050265136)) (node (node (lf 18144022454287) (lf 8486430102297896402974) (lf 18144022454287) (lf 18144022454287)) (node (lf 94300641405253634983526424) (lf 1022439172344627238) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110882003) (lf 7674593220167616217120) (lf 122610110882003) (lf 122610110882003)) (lf 140204511576254)))) (node (node (node (node (lf 286731) (lf 3178761) (lf 286731) (lf 286731)) (node (lf 88521357615255) (lf 102266124582956) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 1130531062167699512) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048106303450790821912) (lf 8560172043696106668064) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 10403029131) (lf 3424567) (lf 10403029131) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 139650460008506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 401441) (lf 6936714439023520940044) (lf 401441) (lf 401441)) (node (lf 1859747) (lf 8560226106682844512324) (lf 1859747) (lf 1859747))) (node (node (lf 12013707411) (lf 3375461) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 9150621013826612281444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 8559964871516177481748) (lf 13758980235) (lf 13758980235)) (lf 1958115)) (node (node (lf 50031738740763) (lf 1026938371845161046) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 882787998591647766) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912791199888) (lf 7674701301061115166742) (lf 114912791199888) (lf 114912791199888)) (lf 8121131061))) (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 100067638165556) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810925) (lf 1022439173955239998) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 8560226089090658467876) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11610988683) (lf 3490115) (lf 11610988683) (lf 11610988683)) (node (lf 7046832169) (lf 117661569302606) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 5534689832924518449166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731273252903)) (node (node (lf 12147925139) (lf 3391851) (lf 12147925139) (lf 12147925139)) (node (lf 855780697633505422) (lf 1022413881831981068) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323589) (lf 7231916391796985692180) (lf 130306155323589) (lf 130306155323589)) (lf 8389501005)) (node (node (lf 102815008776339) (lf 16912449543) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855654) (lf 1022413883174158368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 8191075029336124031002) (lf 14430134419) (lf 14430134419)) (lf 66528440295481))) (node (node (node (lf 1171591) (lf 3277083) (lf 1171591) (lf 1171591)) (node (lf 88521290481808) (lf 9371972909123995729972) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341855) (lf 5534662810227242549260) (lf 8523341855) (lf 8523341855)) (node (lf 52232909938767) (lf 7674692308155511570480) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10671480971) (lf 3408207) (lf 10671480971) (lf 10671480971)) (node (lf 12550774955) (lf 119861129461846) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 7010456380421731205134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642343)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 1022408384407977998) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 7674539171474529533974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 12684894357) (lf 6862999530218191224862) (lf 12684894357) (lf 12684894357)) (node (lf 855785096552431766) (lf 1022425978070679588) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14295802005) (lf 8191210137324945391642) (lf 14295802005) (lf 14295802005)) (lf 2056411))) (node (node (node (lf 79791760605869320014184452) (lf 3326245) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88255274414891845003001860) (lf 9150620988537844842550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228358177) (lf 7674521151578461880332) (lf 4228358177) (lf 4228358177)) (node (lf 140202699579599) (lf 8560289146082511536176) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10805715087) (lf 3211609) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238057828838834188) (lf 8486529214475047567450) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 6936768483318561112078) (lf 7047028807) (lf 7047028807)) (lf 136355080077480)) (node (node (lf 5972893717) (lf 1144008872412823596) (lf 5972893717) (lf 5972893717)) (node (lf 31339638579221) (lf 1130500273425743892) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 7674584207470803320854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958515)) (node (node (lf 34636831121431) (lf 119857371365406) (lf 34636831121431) (lf 34636831121431)) (node (lf 136901614297241) (lf 1022420481317765168) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610110881943) (lf 7231916398394055458848) (lf 122610110881943) (lf 122610110881943)) (lf 8523817073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 9371864818334892130348) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 1022424880169648188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441764505) (lf 8560226086891635212320) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476787339) (lf 3309881) (lf 11476787339) (lf 11476787339)) (node (lf 15503515811) (lf 113263388508236) (lf 15503515811) (lf 15503515811)) (node (lf 97322144410151951708749891) (lf 7231916387398939181068) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 107598678076773038304280612)) (node (node (lf 14161207443) (lf 3539301) (lf 14161207443) (lf 14161207443)) (node (lf 11879669903) (lf 1144040757645934694) (lf 11879669903) (lf 11879669903)) (node (lf 14698504387) (lf 7674539170375017906196) (lf 14698504387) (lf 14698504387)) (lf 1859787)) (node (node (lf 10404368998033136959498) (lf 14630821978) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846776247694688404) (lf 1022405086678351898) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167571) (lf 7674737329858134196246) (lf 5839167571) (lf 5839167571)) (lf 7852564565))) (node (node (node (lf 106501) (lf 3277077) (lf 106501) (lf 106501)) (node (lf 7010483411371519295630) (lf 112162266251316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 1022431477776384068) (lf 12685107373) (lf 12685107373)) (node (lf 14967070875) (lf 8560118003799113007142) (lf 14967070875) (lf 14967070875))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416524455) (lf 136353267253326) (lf 12416524455) (lf 12416524455)) (node (lf 125907840311491) (lf 5682272792713718054926) (lf 125907840311491) (lf 125907840311491)) (lf 131407277777095)) (node (node (lf 14295670933) (lf 3408241) (lf 14295670933) (lf 14295670933)) (node (lf 1071961176731336846) (lf 1022421578413490188) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306155323533) (lf 8191147083631627206676) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941)) (node (node (lf 8043618172539877081226) (lf 17046757502) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107957927) (lf 1022420480244023328) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 6936768489915630878746) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313))) (node (node (node (lf 139271) (lf 3211553) (lf 139271) (lf 139271)) (node (lf 11476967587) (lf 9372080995515052818484) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 6936615359831718608908) (lf 12819325111) (lf 12819325111)) (node (lf 52232909873183) (lf 7305766433879904206896) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 136353804124246) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 8559982882616152113166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108807456308923179341512744)) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 846754801915494414) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 6125039690877872898070) (lf 122609573945543) (lf 122609573945543)) (lf 2089199)) (node (node (lf 1548449) (lf 8412535039611866890270) (lf 1548449) (lf 1548449)) (node (lf 31339772813353) (lf 1022418281623388198) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 8560226083593100328986) (lf 52232775721031) (lf 52232775721031)) (lf 16980484285))) (node (node (node (lf 1187973) (lf 3309863) (lf 1187973) (lf 1187973)) (node (lf 125905692598437) (lf 112162668904506) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228259873) (lf 6125012663782550487052) (lf 4228259873) (lf 4228259873)) (node (lf 1144036915530088654) (lf 7674701319752812838968) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11879456909) (lf 3342681) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 138553766936676) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 7969786151448175050766) (lf 5973352521) (lf 5973352521)) (lf 909411)) (node (node (lf 10268893333) (lf 12214902838) (lf 10268893333) (lf 10268893333)) (node (lf 31339638464533) (lf 1022424877485293588) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 6936768487716607623190) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 811091)) (node (node (lf 52231030448159) (lf 138549069316126) (lf 52231030448159) (lf 52231030448159)) (node (lf 1116994424628740264) (lf 1130512369932877872) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 118211661586583) (lf 8191147090228696973344) (lf 118211661586583) (lf 118211661586583)) (lf 1024121))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 52228882915343) (lf 1144001175227334686) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 846777891659677752) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 8191183119025716002848) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 1384601) (lf 3309873) (lf 1384601) (lf 1384601)) (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499769) (lf 6051252709085342334988) (lf 499769) (lf 499769)) (node (lf 827491) (lf 8191210156016643063868) (lf 827491) (lf 827491))) (node (node (lf 7674638256168252850316) (lf 3490139) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 130304007577741) (lf 139653412798566) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 7674701296663068655630) (lf 6107537483) (lf 6107537483)) (lf 614443)) (node (node (lf 12416393365) (lf 1144026463994478597) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447603) (lf 1022401787874983958) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434569) (lf 7969786155846221561878) (lf 62127843434569) (lf 62127843434569)) (lf 2056403))) (node (node (node (lf 1138823) (lf 3260685) (lf 1138823) (lf 1138823)) (node (lf 122608365609119) (lf 11543642156) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389107771) (lf 972880880249536572) (lf 8389107771) (lf 8389107771)) (node (lf 1117012018962530456) (lf 7305703376888051138596) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 125358016593996) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 7305739392490930634764) (lf 14161600707) (lf 14161600707)) (lf 130307497435301)) (node (node (lf 46732801122323) (lf 3178857) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468623) (lf 1022395190134030348) (lf 16040468623) (lf 16040468623)) (node (lf 12249124497688531386436) (lf 7674566191972782178324) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1941613)) (node (node (lf 10671579275) (lf 15436144742) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930775) (lf 1022424877887946778) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586579) (lf 6051252716781923729434) (lf 6107586579) (lf 6107586579)) (lf 8523800679))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 8191210140077751713934) (lf 117659824472116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 1022439174492110918) (lf 16980091053) (lf 16980091053)) (node (lf 2072795) (lf 7231952435987167510576) (lf 2072795) (lf 2072795))) (node (node (lf 81605370651179753903570950) (lf 3227975) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416589993) (lf 117661971955796) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276495052932) (lf 7674521152677973508110) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071984270166999206)) (node (node (lf 84022336846697872777953286) (lf 3473779) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703085) (lf 1022439170599796748) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 8191210134026410508308) (lf 1695823) (lf 1695823)) (lf 1135037413527748780)) (node (node (lf 10403094669) (lf 1144052852743716988) (lf 10403094669) (lf 10403094669)) (node (lf 105015642841255) (lf 1022408385884373028) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 7969786158045244817434) (lf 119311307530437) (lf 119311307530437)) (lf 136904768684216))) (node (node (node (lf 598021) (lf 3359011) (lf 598021) (lf 598021)) (node (lf 8338730055520019054755) (lf 119858981978166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292319) (lf 7231790286609372577804) (lf 12819292319) (lf 12819292319)) (node (lf 69825364353055) (lf 7969876242132420296752) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 2214731789) (lf 3424597) (lf 2214731789) (lf 2214731789)) (node (lf 33538124898317) (lf 1144031961552912470) (lf 33538124898317) (lf 33538124898317)) (node (lf 963883583311200390) (lf 7674566188674247294990) (lf 963883583311200390) (lf 963883583311200390)) (lf 128108608659625)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 1022435872199081998) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 7231844335302459260950) (lf 131405666967695) (lf 131405666967695)) (lf 7584161841)) (node (node (lf 846764701211852940) (lf 112160789856286) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8120639541) (lf 1022425978204897318) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 7674584212968361459744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140203773386943)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 52231030431767) (lf 9297969755648862617644) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124558541550600218) (lf 1022431476971077688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603545) (lf 7674701306558673305632) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1812045835) (lf 3522869) (lf 1812045835) (lf 1812045835)) (node (lf 56628540153895) (lf 12483166266) (lf 56628540153895) (lf 56628540153895)) (node (lf 3825606689) (lf 7231844329804901122060) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 8191291221909447508030) (lf 1876195) (lf 1876195))) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 138555109113976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 6493929535256949604372) (lf 13893214411) (lf 13893214411)) (lf 2056429)) (node (node (lf 14564139161) (lf 14228185172) (lf 14564139161) (lf 14564139161)) (node (lf 99517816152213) (lf 1022420479572934678) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226405969936) (lf 8560117995003019984918) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1728691))) (node (node (node (lf 1204363) (lf 3244303) (lf 1204363) (lf 1204363)) (node (lf 105014032031887) (lf 1144008871808729132) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094074925) (lf 1044959920737026108) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002698) (lf 7231970443788607258660) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825541157) (lf 139651667968076) (lf 3825541157) (lf 3825541157)) (node (lf 46734412161093) (lf 8191210129628363997196) (lf 46734412161093) (lf 46734412161093)) (lf 1062975421309026468)) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819161231) (lf 1022405085738827788) (lf 12819161231) (lf 12819161231)) (node (lf 13758980293) (lf 8560027921910960783380) (lf 13758980293) (lf 13758980293)) (lf 8389501029)) (node (node (lf 14698111123) (lf 1106032) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 1044959918455324698) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 7010483408616565243930) (lf 14295916691) (lf 14295916691)) (lf 7986667575))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 1297054836638023696) (lf 136351522422836) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4228341791) (lf 1044959922079203408) (lf 4228341791) (lf 4228341791)) (node (lf 2072781) (lf 7010609521500759752752) (lf 2072781) (lf 2072781))) (node (node (lf 10671497359) (lf 3440973) (lf 10671497359) (lf 10671497359)) (node (lf 3959791659) (lf 136353669906516) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 6125012664882062114830) (lf 47834058006599) (lf 47834058006599)) (lf 62129454243941)) (node (node (lf 87421443301523) (lf 3309943) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686313) (lf 1022401787338113038) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784527) (lf 6051225692985136201750) (lf 52232238784527) (lf 52232238784527)) (lf 8523735143)) (node (node (lf 1269901) (lf 94568603549726) (lf 1269901) (lf 1269901)) (node (lf 855785096552530086) (lf 1022420480512458788) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564368581) (lf 8560117997202043240474) (lf 14564368581) (lf 14564368581)) (lf 1007675))) (node (node (node (lf 335897) (lf 3227941) (lf 335897) (lf 335897)) (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298398) (lf 6493929530858903093260) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122610245099679) (lf 8560181059691454447664) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5436088337) (lf 3473751) (lf 5436088337) (lf 5436088337)) (node (lf 33538124849165) (lf 136354072559706) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 6936714440123032567822) (lf 4899528773) (lf 4899528773)) (lf 128108541542568)) (node (node (lf 5972893719) (lf 10604306462) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 1022407285298987028) (lf 12550824083) (lf 12550824083)) (node (lf 122609439662223) (lf 8191075027137100775446) (lf 122609439662223) (lf 122609439662223)) (lf 974965)) (node (node (lf 34636831121435) (lf 116558836432926) (lf 34636831121435) (lf 34636831121435)) (node (lf 101717107974297) (lf 1044959919260631078) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 6789194540624220913696) (lf 119311441748167) (lf 119311441748167)) (lf 1148555359906676926)))) (node (node (node (node (lf 548875) (lf 3211529) (lf 548875) (lf 548875)) (node (lf 88521357615247) (lf 9371783753541599313964) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911276699) (lf 855787289937690684) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 8560181050895361425440) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 11476770955) (lf 3522871) (lf 11476770955) (lf 11476770955)) (node (lf 10847144912192706764806) (lf 8486529196882861523002) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11806195463340117327904) (lf 7674584201973245181964) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1876069) (lf 8560226107782356140102) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 9371981942711529554020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 5903651739295679725588) (lf 13893198019) (lf 13893198019)) (lf 2056431)) (node (node (lf 50031738707987) (lf 1117010363385823237) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571364) (lf 1022425977131155478) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912791199888) (lf 8191210135125922136086) (lf 114912791199888) (lf 114912791199888)) (lf 8389566565))) (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 8486322028001467220020) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 1130525565012131902) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 6789194543922755797030) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 11611021453) (lf 3178821) (lf 11611021453) (lf 11611021453)) (node (lf 7046897705) (lf 8412679181188222074958) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 5903624714399380570126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108203214782563847118798918)) (node (node (lf 14295408787) (lf 3441003) (lf 14295408787) (lf 14295408787)) (node (lf 1071961176731369638) (lf 1022418279878557708) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912724033677) (lf 7305703368091958116372) (lf 114912724033677) (lf 114912724033677)) (lf 8389500973)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730989123407855638) (lf 1130500274231050272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 8560009910810986151962) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121032793))) (node (node (node (lf 1237127) (lf 3408159) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 9371981916323250487348) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 5903597691702104670220) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451415) (lf 7969840213335401267248) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13892706443) (lf 3440975) (lf 13892706443) (lf 13892706443)) (node (lf 1400995) (lf 981902374027870294) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 7231817309306648477710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454243881)) (node (node (lf 118208171532435) (lf 3375485) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 1022413881966198798) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 8191048005539336503318) (lf 114912858300615) (lf 114912858300615)) (lf 16040911055)) (node (node (lf 1319061) (lf 98966650126366) (lf 1319061) (lf 1319061)) (node (lf 855784546461073558) (lf 1022431475628900388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 972894631594852500) (lf 8560172040397571784730) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056379))) (node (node (node (lf 1187975) (lf 3162407) (lf 1187975) (lf 1187975)) (node (lf 99517413499043) (lf 1144014369366868022) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228325425) (lf 8559964867118130970636) (lf 4228325425) (lf 4228325425)) (node (lf 122609976598687) (lf 7305757431078695960632) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 11879456911) (lf 3227993) (lf 11879456911) (lf 11879456911)) (node (lf 103915728511147) (lf 1144034160576168026) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 7231916388498450808846) (lf 5436416069) (lf 5436416069)) (lf 893027)) (node (node (lf 3825475609) (lf 819754097153851444) (lf 3825475609) (lf 3825475609)) (node (lf 33538661834773) (lf 1022418280415428628) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191291231262545068174) (lf 6494001593950499291158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974947)) (node (node (lf 52229017165847) (lf 125354929586206) (lf 52229017165847) (lf 52229017165847)) (node (lf 136901614280873) (lf 846773495223779376) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441649815) (lf 7305703374689027883040) (lf 119311441649815) (lf 119311441649815)) (lf 1040505)))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 105014166282391) (lf 9371873825534146887724) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227823600260169882) (lf 891816086956720188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043033) (lf 8560289137286418513952) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 15503646887) (lf 116561923440716) (lf 15503646887) (lf 15503646887)) (node (lf 13356277955) (lf 7305703363693911605260) (lf 13356277955) (lf 13356277955)) (lf 107598678076771388835266596)) (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (node (lf 12819243175) (lf 9372063008604333998182) (lf 12819243175) (lf 12819243175)) (node (lf 14698504331) (lf 8559982885914686996500) (lf 14698504331) (lf 14698504331)) (lf 1859755)) (node (node (lf 10404369013426501148690) (lf 14630838362) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 846777897163456660) (lf 1022407285701640218) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 7969930271034297679894) (lf 6107603027) (lf 6107603027)) (lf 7852564533))) (node (node (node (lf 172037) (lf 3293461) (lf 172037) (lf 172037)) (node (lf 8191075032088930599054) (lf 9298077846437966217268) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091067) (lf 1022435875822960708) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 8560136018197622521894) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1171471) (lf 3293509) (lf 1171471) (lf 1171471)) (node (lf 15637749927) (lf 138552290541646) (lf 15637749927) (lf 15637749927)) (node (lf 125908377182403) (lf 5903633721598635327502) (lf 125908377182403) (lf 125908377182403)) (lf 131407277777063)) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176328683662) (lf 1022424876948422668) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15906480325) (lf 8560081965106489327636) (lf 15906480325) (lf 15906480325)) (lf 15906676909)) (node (node (lf 10805797013) (lf 1035953267547095140) (lf 10805797013) (lf 10805797013)) (node (lf 101717107957911) (lf 1022424878290599968) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610133) (lf 7010555466210603302938) (lf 64327403610133) (lf 64327403610133)) (lf 136904835801273))) (node (node (node (lf 204807) (lf 3244321) (lf 204807) (lf 204807)) (node (lf 12013838499) (lf 102266795671606) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866551) (lf 5903624713299868942348) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 7674701315354766327856) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1140973581) (lf 3244369) (lf 1140973581) (lf 1140973581)) (node (lf 12550758539) (lf 138552827412566) (lf 12550758539) (lf 12550758539)) (node (lf 118211393151171) (lf 6051252710184853962766) (lf 118211393151171) (lf 118211393151171)) (lf 108807751456828358694338600)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282405043) (lf 1022421578547707918) (lf 12282405043) (lf 12282405043)) (node (lf 131405666967751) (lf 6493974572352735019030) (lf 131405666967751) (lf 131405666967751)) (lf 1958095)) (node (node (lf 12684796045) (lf 9371765731446508404766) (lf 12684796045) (lf 12684796045)) (node (lf 66524279136309) (lf 846767996055027750) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317923927) (lf 8560289133987883630618) (lf 65427317923927) (lf 65427317923927)) (lf 139105000063164))) (node (node (node (lf 1253509) (lf 3326247) (lf 1253509) (lf 1253509)) (node (lf 125906229502117) (lf 9298077849736501100602) (lf 125906229502117) (lf 125906229502117)) (node (lf 516145) (lf 6493947545257412608012) (lf 516145) (lf 516145)) (node (lf 1004422578034032798) (lf 8191210153817619808312) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 8560081961807954444302) (lf 7047094345) (lf 7047094345)) (lf 1007727)) (node (node (lf 10805780631) (lf 1144014369366392839) (lf 10805780631) (lf 10805780631)) (node (lf 33538661720085) (lf 1022425976996937748) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 7010555464011580047382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 811059)) (node (node (lf 17044242358287) (lf 139648580960286) (lf 17044242358287) (lf 17044242358287)) (node (lf 1116994424628740248) (lf 1022431476434206768) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122609976533143) (lf 8560081971703559094304) (lf 122609976533143) (lf 122609976533143)) (lf 1024113))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 52231030431771) (lf 7527082324569524437036) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638710399003) (lf 1022420481854636088) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 8560118000500578123808) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 756688309946728580) (lf 3375413) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 8412526040113757855876) (lf 119859250413626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094042145) (lf 6125039685380314759180) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 8560226102284798001212) (lf 843875) (lf 843875))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 16643981424) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 8191210130727875624974) (lf 6107553867) (lf 6107553867)) (lf 109412288176133264657432618)) (node (node (lf 14563877013) (lf 1144026463994478599) (lf 14563877013) (lf 14563877013)) (node (lf 101716973740197) (lf 1022405086409916438) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 8191147084731138834454) (lf 62127843418185) (lf 62127843418185)) (lf 2056371))) (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 87421577519247) (lf 136350985551916) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 999902478013808700) (lf 33539064504365) (lf 33539064504365)) (node (lf 136354006220952) (lf 7674638258362913259556) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825541159) (lf 13691125836) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 7674674273965792755724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1062977070778040516)) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819194023) (lf 1022398488668962828) (lf 12819194023) (lf 12819194023)) (node (lf 12249124496039062568972) (lf 8560009907512451268628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194661)) (node (node (lf 12550660251) (lf 917509) (lf 12550660251) (lf 12550660251)) (node (lf 65425170178103) (lf 1022425977399590938) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430150867) (lf 6125039693076896153626) (lf 14430150867) (lf 14430150867)) (lf 8523800631))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 1044959921408114758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980287693) (lf 7674674293757002055728) (lf 16980287693) (lf 16980287693))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15637815465) (lf 119860995244116) (lf 15637815465) (lf 15637815465)) (node (lf 8412670172895966150788) (lf 8191029986742780477454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1044962122311188646)) (node (node (lf 84023517438318590189256710) (lf 3506547) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672337) (lf 1044959917515800588) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784583) (lf 8560145015501272629268) (lf 52232238784583) (lf 52232238784583)) (lf 1957999)) (node (node (lf 12684845205) (lf 1144052852877934716) (lf 12684845205) (lf 12684845205)) (node (lf 105015642841239) (lf 1022413883442593828) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530389) (lf 8191147086930162090010) (lf 119311307530389) (lf 119311307530389)) (lf 1024123))) (node (node (node (lf 204817) (lf 3424547) (lf 204817) (lf 204817)) (node (lf 1351717) (lf 12214730806) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 8559955859918876213260) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357382309134366) (lf 8560172052492199690288) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 3288473613) (lf 3473749) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350181) (lf 9372062999808240975958) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035941177349128326) (lf 8191075022739054264334) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136904835915945)) (node (node (lf 1677910037) (lf 3506559) (lf 1677910037) (lf 1677910037)) (node (lf 12282388643) (lf 1022439170734014478) (lf 12282388643) (lf 12282388643)) (node (lf 122609439695047) (lf 7305631311597431685142) (lf 122609439695047) (lf 122609439695047)) (lf 62129454063665)) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 1022431475763118118) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151126) (lf 8560027928508030550048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204511707358)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 86441664369572614550798358) (lf 9371756731943835041836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178115550791936065562) (lf 1022435875017654328) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 8191210140623480274976) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1812062219) (lf 3359031) (lf 1812062219) (lf 1812062219)) (node (lf 10846928731713944436742) (lf 136351925076026) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 466993) (lf 7674566187574735667212) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 8191327250706466537534) (lf 1892579) (lf 1892579))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 6789077440436839301140) (lf 13758980291) (lf 13758980291)) (lf 1941707)) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 1022421579084578838) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912858316945) (lf 7231970436092025864214) (lf 114912858316945) (lf 114912858316945)) (lf 137454121795762))) (node (node (node (lf 1335435) (lf 3260687) (lf 1335435) (lf 1335435)) (node (lf 122606218076303) (lf 9372062976718496792620) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389107765) (lf 1022424880303865918) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844703002650) (lf 7674692301558441803812) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 9887797121270329483268) (lf 3547567) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7046766629) (lf 9372062994310682837068) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 8560172032700990390284) (lf 55531042086981) (lf 55531042086981)) (lf 1892455)) (node (node (lf 10182981059645083369476) (lf 3342697) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040386703) (lf 1022407284762116108) (lf 16040386703) (lf 16040386703)) (node (lf 112713566560397) (lf 6789194534027151147028) (lf 112713566560397) (lf 112713566560397)) (lf 7315693645)) (node (node (lf 12550627467) (lf 16912449541) (lf 12550627467) (lf 12550627467)) (node (lf 65425170161703) (lf 1022407286104293408) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698602707) (lf 7231844337501482516506) (lf 14698602707) (lf 14698602707)) (lf 113039213253971785714155574))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 10805829785) (lf 138550545711156) (lf 10805829785) (lf 10805829785)) (node (lf 8523341883) (lf 1044959922616074328) (lf 8523341883) (lf 8523341883)) (node (lf 138553096569036) (lf 7231970450385677025328) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417387) (lf 138552693194836) (lf 1417387) (lf 1417387)) (node (lf 56630687899719) (lf 6493947546356924235790) (lf 56630687899719) (lf 56630687899719)) (lf 66527500755045)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686289) (lf 1022405085873045518) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 6493947550754970746902) (lf 52232104501263) (lf 52232104501263)) (lf 7449927759)) (node (node (lf 1548443) (lf 9297933719155262193694) (lf 1548443) (lf 1548443)) (node (lf 855785096552530070) (lf 1022421580024102948) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564368533) (lf 7674692296060883664922) (lf 14564368533) (lf 14564368533)) (lf 2072827))) (node (node (node (lf 598041) (lf 3260709) (lf 598041) (lf 598041)) (node (lf 88253503491431971867082756) (lf 8486529194683838267446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228358201) (lf 7231799293808627335180) (lf 4228358201) (lf 4228358201)) (node (lf 140202699612367) (lf 8191291214212866113584) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 59926403915789) (lf 138553095848026) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416071) (lf 7305658328797149446158) (lf 5436416071) (lf 5436416071)) (lf 1117020816129425576)) (node (node (lf 2214797333) (lf 11543814188) (lf 2214797333) (lf 2214797333)) (node (lf 6863008549520194945170) (lf 1022408384810631188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 8560009908611962896406) (lf 131405532684431) (lf 131405532684431)) (lf 958563)) (node (node (lf 52229017165851) (lf 117658348077086) (lf 52229017165851) (lf 52229017165851)) (node (lf 136901614297269) (lf 1022418282294476848) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441748119) (lf 6936768493214165762080) (lf 119311441748119) (lf 119311441748119)) (lf 8523849841)))) (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 105014166282395) (lf 112161729380396) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029098) (lf 1022421581634715708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601361141784) (lf 7969930276531855818784) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 13624254603) (lf 3178809) (lf 13624254603) (lf 13624254603)) (node (lf 10847144912192639614982) (lf 1144016568390123578) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 6789194529629104635916) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8560289163674697580624) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 1144039658134306916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698537163) (lf 6493947549655459119124) (lf 14698537163) (lf 14698537163)) (lf 1958091)) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 50031738707979) (lf 50031738707979)) (node (lf 846777897163571348) (lf 1022439171270885398) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027440272) (lf 7305793441184017317910) (lf 14027440272) (lf 14027440272)) (lf 8389566549))) (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 122608365592727) (lf 102266661453876) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107381) (lf 1044959920871243838) (lf 12685107381) (lf 12685107381)) (node (lf 14967070931) (lf 6936768496512700645414) (lf 14967070931) (lf 14967070931))) (node (node (lf 112711552868493) (lf 3195205) (lf 112711552868493) (lf 112711552868493)) (node (lf 11342766245) (lf 119860592590926) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943859833552900) (lf 6493920524759159963662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 108202919607636519910162470)) (node (node (lf 117110136283283) (lf 3457387) (lf 117110136283283) (lf 117110136283283)) (node (lf 1071953479747289230) (lf 846753702403866636) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15906513101) (lf 7674638249566820237332) (lf 15906513101) (lf 15906513101)) (lf 7315497005)) (node (node (lf 102815008776331) (lf 17046741118) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730988573316399126) (lf 1022418281220735008) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 6493992588950267789338) (lf 1744981) (lf 1744981)) (lf 8121032761))) (node (node (node (lf 1368199) (lf 3522847) (lf 1368199) (lf 1368199)) (node (lf 87650737709102135901454371) (lf 1144013269855240244) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 6051171644292049518604) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938719) (lf 8191201142220318539824) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13892837519) (lf 3457359) (lf 13892837519) (lf 13892837519)) (node (lf 1532075) (lf 125358687682646) (lf 1532075) (lf 1532075)) (node (lf 98531217821732469624815622) (lf 7674539167076483022862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66528037642341)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 1130500273023090702) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 8559982887014198624278) (lf 122609573945547) (lf 122609573945547)) (lf 1958119)) (node (node (lf 12684894349) (lf 9297969747952281223198) (lf 12684894349) (lf 12684894349)) (node (lf 1515577) (lf 1022439172210409508) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7969930273233320935450) (lf 1761367) (lf 1761367)) (lf 8389566525))) (node (node (node (lf 1253511) (lf 3211559) (lf 1253511) (lf 1253511)) (node (lf 125906229436579) (lf 9372062982216054931510) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228325409) (lf 5903651734897633214476) (lf 4228325409) (lf 4228325409)) (node (lf 140202699579551) (lf 7674692312553558081592) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14026940559) (lf 3277145) (lf 14026940559) (lf 14026940559)) (node (lf 103915460059301) (lf 15301738596) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286981) (lf 7305703364793423233038) (lf 5973286981) (lf 5973286981)) (lf 893003)) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 5972959257) (lf 5972959257)) (node (lf 33538930286629) (lf 846758100450377748) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781587041621250719886) (lf 7305658333195195957270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974931)) (node (node (lf 34636831121423) (lf 10604118046) (lf 34636831121423) (lf 34636831121423)) (node (lf 136901614280857) (lf 1130506872374657072) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976631495) (lf 7674638256163890004000) (lf 122609976631495) (lf 122609976631495)) (lf 1040497)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 122606352326807) (lf 116559775957036) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 1022425979681292348) (lf 1548349) (lf 1548349)) (node (lf 136903762026649) (lf 6789149506826970382372) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 117661435084876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713411) (lf 7674638245168773726220) (lf 13624713411) (lf 13624713411)) (lf 130307766132933)) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (node (lf 11879637135) (lf 1144052852273938544) (lf 11879637135) (lf 11879637135)) (node (lf 8043708269824413548682) (lf 6493974571253223391252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056395)) (node (node (lf 10404369013426501148682) (lf 15301910628) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1499191) (lf 1022408385213284378) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 8191291199919214952470) (lf 6107619411) (lf 6107619411)) (lf 7852433461))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 8191210140627843104918) (lf 113261777895476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 1022439174357893188) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 8191210143922015158310) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 43432789811215) (lf 3342661) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653541) (lf 139651802185806) (lf 11879653541) (lf 11879653541)) (node (lf 125908377247941) (lf 6493929531958414721038) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 1022425976460066828) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 7674674278363839266836) (lf 13758931085) (lf 13758931085)) (lf 16980484301)) (node (node (lf 10805797005) (lf 1035953267681312868) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091751) (lf 1022425977802244128) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623812) (lf 7231916395095520575514) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712007896))) (node (node (node (lf 139269) (lf 3277089) (lf 139269) (lf 139269)) (node (lf 11476983971) (lf 112162400469046) (lf 11476983971) (lf 11476983971)) (node (lf 12819325087) (lf 6051198665889813790732) (lf 12819325087) (lf 12819325087)) (node (lf 69825364418639) (lf 8191210149419573297200) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731791) (lf 3260753) (lf 2214731791) (lf 2214731791)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 6493974567954688507918) (lf 127007486173379) (lf 127007486173379)) (lf 108807751488355205487591464)) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550840499) (lf 1022424877082640398) (lf 12550840499) (lf 12550840499)) (node (lf 114912858267791) (lf 6789122477532624715798) (lf 114912858267791) (lf 114912858267791)) (lf 62129856913489)) (node (node (lf 1220749) (lf 102265185058846) (lf 1220749) (lf 1220749)) (node (lf 3825655849) (lf 1022420480646676518) (lf 3825655849) (lf 3825655849)) (node (lf 52232775720983) (lf 6125057710773940551712) (lf 52232775720983) (lf 52232775720983)) (lf 2089087))) (node (node (node (lf 1384581) (lf 3375405) (lf 1384581) (lf 1384581)) (node (lf 6641602578041397330052) (lf 9371864826031473524794) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516129) (lf 6789095450437302304780) (lf 516129) (lf 516129)) (node (lf 1144036915530088606) (lf 8560145035292481929272) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 11879587985) (lf 3391835) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 15435956326) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 7674674275065304383502) (lf 7047159881) (lf 7047159881)) (lf 909387)) (node (node (lf 12416393367) (lf 12483338298) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 1022439171136667668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7231916392896497319958) (lf 1712209) (lf 1712209)) (lf 679987)) (node (node (lf 34636696870935) (lf 8486529181489698734110) (lf 34636696870935) (lf 34636696870935)) (node (lf 9150418326558640242840) (lf 1130517867491098672) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878962176198) (lf 6936804522011184791584) (lf 999917878962176198) (lf 999917878962176198)) (lf 991345))))))
set_option maxRecDepth 524288 in
private def p30138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9963498264894f1a4425346c98d1e1b220aec05502b9057e02a815e82c701540b1416180aa058206cc05301b102ee02180ba827b011409e415b80aa056a354c68d0d511aae34686aa8d8f1a3c36346c58d1e1b12361c68f0d8509fe023827e850f011c1434283808e0a0a142c0470509130e02484c28983012426044c78092131a262c0490989132602484c8882f1f5420b44198faa106220dc7d508351ab634686ac8fbb1f3c3ee455580a615527cac0471f293b760248edc9003200400d409d813a1c8a7d9c073025220dc40a44a589d21a44252878e9f631e3c0908f7e85bb1c7416e82db1f5f1e3c7d6c5b10b6600e27bfc71d1efd3dc60b98f709eff1c6c0518f069c5338dc72083a91af537fe7148dff091e37ba714c4910926390270fc3d91efe09b471486b31c3d155607b85591f55128e2aa84a309cd3eae04e80d89f531cc413682f09f433e8402c86049f4f187c3e14fa5891e124c7024f9787e63e5a7d1c6190f853e863028601094a139a7cfc18102fe1f0a7cec7bf0f823e6e0c683f89f3317243c74f9787e2021a7cac07900520a0a6d7cd071d1a15247454ce380aa015c1ea489d99c635940fe8dae9023204444e4f938d0a244c443869b06fe1b2c7c8c3d70f813ae63ca872d0f8e3ae27c7c88b110724f44414f8d8a0e3a7a7c5c49317e53e26022804716f22f341bd8c069f0f0bd439148d7927a235a7c2c0450086007c00e81e50c7606ea7c1c5ed0f1d3dfe1368f7e9f030dbc3c74f7f8e621a143ce842d06aa0f6434d8f7d86fe245e48b893d11153c9e16684231e4d3dee48a894f11013ace759878097db0a8c5f64f699ed201ca7bcc93d122d031e02580c68193012c06448179296205c0394f7791c2093445488629e9701cc7a5826e9eeb24544a789589ee705fc0434f5591e221064a8884092af06247aa494192ae25043c04f5b849a3d6c4224f71808216ec7b5812b1edf23cc41bc953106d3db6507842914293dae27b86169ed33d6440a4f6780a6015c19b4f658212051a559cab3157e194c56f4ab38caa1964559465f95e22adc32f8ad2904306040ad419f833e2082449c94f11253d8e3ce8943929e250c3c048f5929623d27b0c859105325444144f5f849a3d7647a8f5b929621727acc95310413d5e0c58f5581fe021a7a9c101010d3d460c687c09e9f20844a988429e9b01344218146956b195432c8ab4933f267c4d080869e9721ac40a4f4981ee0ce27a3c617103301cc40c88f69e8b014c19e486d929621b27a1c0f7010d3d060c680869e7f103445386349e7b0f541e6811702fe057279dc1010b2d3a8621d8ea09e730db41b58f089e1b1f443ad8f0c9e6f1f2c1ad81931d4e18bc453c8a7115e241a79ac7d10ea61fa21dbc7ad076d3cce07f825291d7253c47549338e96160438389330aa13cc608180869e5f22bc4534f018f9a115c7804f2d8f9a0d6c22a84089e573ab44aa4f278f9a112c7804eb78f9a11340c98f2708161c1475b4f2982061662793c44d1d393c9607a80d8876f050c1db46b589a21ad2791c2c5080521364a8884c9e43206403949339266255c469489b921e226a78fc6bf0ddd2046408887e926f24dc3834f1d81ae15e278dc2d3087602e418948fd92be23f278cc4e31d353c5e08b81629e2b16ac2d680389e2705641ea4f118a32145401c4f0f89c61b24196857c8d731a1c35c4f0d88c21fa2785c4670fd124c615e82b70d51241640889310e0d2036406890491ff255c47f4f098a26143c01c4f078d221a4c01c4f058b5e19b431f48cf927a233a781c68d0e721aa2491c0d705ae117c19c4921929e24821fec3fd0e0d23b6491893d11d93c061ad84089dff1da43b18e729dfb23f44af89549df71d5c14f4ef9821e04f2506c7571d79282e5058a0f0fde283240cc93910313bde1b4878f02360f3a77ac49d09cd3bce02382b704b20a0a778c3c107f13bbe41b819f92a6216a0cec19f00220672089c11502261e3a776c06900c602340534eeb86be105a774c35d079d3b9e2f5878e9dcb0114771c185010d3b4635f8ed08d831a3c36087229dc309641404edf80b2128c28684e49dbb1a3434884c29c23384470a84ed1c25384627984f91c213b6e3ea82d30e453b660c68ed49daf010c185853b01753b4602b8ed09dab015c15d80869da71d6c2364511859e1d0c28887229da30a7c01b84e89d9f01640434ecd87fe1b8c1414e1b8eca1da470d4ecb86020d42764c68f1d8f1f443c74ec587360fe2761c38f07f13b060e881d7073521ae4a9886a9d7b0adc75e4ebf8312094a75ec05704b20a7a010c05705760a7c01080869d770054004800100e6134c40988c192a2230275cc9550fb11bde3e3889d114a20444068955120a18bc31887710dee1f6275bc77f0c653ad63e787390fb911663e487a708b21f8a37ac6f50fb22554408889d127e102438187808deb1bd437c878108123ace4a1894f11413ac604086229d5f1d742be4ead92be2272755c15904893a8e342879d0e623a8a754c23f064208f2353c68d0d4d22b6422894b1059203e40788ac9d4f064c208420f8286083a752c7d30b5e19a428b863e913f255c44f4ea384da1a72750c2d30831236e414895111b50ff64ab893287f70ff404283fa9d3f1f2c2ce862c9d3b1f2c0c9840c9d371a3c3ab829d0d913a66040808506a1) (q (ReplayFast.packedGroup 6 0x4a482e8146a12b022c0635093818a20ac7ac80a8a123024407880d8a11f1e2c1e8508d857e0a0a82dcf1120b5422e1608280a1130d541ec837ea10f03fc75f508583e205a483b810d105a21140a350838092021a840c6a3099141fe04880ba8b6b16d43c7507d9e2a175283dc10d028941e60c28391080541de04780c49ccb13ec27a8e64a0eb0a9414a507390e22052838c3c102c141be40a89090dc141b61e0817f080141ae7d68600a0d30954137506785fa0a02832d0431611418e3ea835f08361c743c750378faa40da826c365209941860be8160a0bf04a482ec8371085416e3aa872299c307f4670504188a2410282cc3552009415e1bd8c8aa0ab0abc790505388321c643f450178e5e405a828c8251075413e1ab84210815413622d82d70839412e2828526a0933d54309504794962bdc1368a24a083050c3d690409ff3064c7fc5045822e0572821c7f1161541061ec8355076940fe1f79028a07b050c1da4ff9884a11347fc503b88ba1fa281cc7410fb940de1b2878e9f9718247e5503584ce40ce25486aca0631d5427186c28d3709b43ce869aa05f0d544a1502d8e0a1042815c7790fc540a61ae8396926f1d6c49b47a18f42250a813c3ef0f8540961ae83ef0729408e1678312a0430b3c391501f81ca02ba80ec5a70f1d406e136837ea03316743175017895e1a7280ac35f05ba3baa809c13b072d22563a986c88f0322543c0501185ba106a807c7010c59401e3cc8735200d1cce3998efca01b050c26885e8a01705ec0ad500984fa1aa2803c4330fb1401634387ab1285400e09d85d48a7b14f43915001907204a27ffc81710590ede1ad83b69ffb22c42f34ffb86b6102a7fcc6f708153fde0c081609feb22343c04ff38eb61fa27f8c18b0c513fbe38286349fdb06242004feb810216627f4c35f072d3ed621d8fb49fcf0c243914fe582fa056a7f1c27d1fc31cf43564fdf810218a2206c423059a10327eec75d0e453f6e0c586269fb30d7c3c74fd785a63baa7eac0f70b313f4e3c78fd1894213027e7c7530fcd3f363cf89429f971b2c3df4fc98dc61d5c3614fc784ba09fa7e2c49d09c923be46788e6916323bc4584fc38ea61b243618fc1857a1bca7dfc4b1115201ca7dec4af12ad3eee0bf815a9f7306343144fb785921bb27dac2d308353e4e16486f09ecb10dc20d4f3f858a0fe279ec8151e6f21ec147495d92ba1f62787c2d7082d2546397895092af255c4a44efd9dfa1f62785c80310553bc60a4884110153b3604c80d89d971d6c3f34ec38d3216fc753c8e9123112fe39d84bf0d4d3a7e163808699c7167c282862c92bf0b1c37649578b7e23944804953822e056a4a8c4af0d31253e3ac87e68aeb1c5c2ba494d893a13a24a5c801101525262828e9e928f1e747c949458eaa3c3a49fc7cd1e7d24ce28089328f8f0b0476646f58f8e1bd249ec4551e6d1ea66718f3c8d6b1ea435a49398f9a3a9a49bc7d11e1524d60268f64925f0b144ab492d82fe3bc2495c2c11d8524a607d8eca8d6f1a1c35b440d8f9a103234cc6850d3104a601e812884e300fc1384273807e09ca137c03f04dd12de02084b68967010425944b1808212c225ac041096902ae01d80aa815b00ec05640a78076029a054c03b015102be01d80ae829301340a44147809a051a0a5c04d029505160268144825b00f409640c38096030a062c04b01890a4602782908527013c149428f809e0a3a14bc04f052d04c601e81308973010425c4295809e0a52097c03d025d04ae01e812a89ab014426a44d780a2135a269c05109a5136e02884da89b3014426c486592be219240dc95f103524764af891c911f257c44748079272201a45dc939117521be49c886e904b24e44124911927224aa417c939105d237e49c88de918f24e4463480592962012462c94b125122e64a588b890f3252c43c48459296211241cc94b107122be4a588c4912b22bc44a488d915e223242bc8af10ad2076488881c91df244447748e9922223a2468c91111a1245649e89368937253c24d4257929e095a444c94f111123964a788e4917f253c48a48a9915222fa487c8a9125d23ee45488fa91c322a447048cb9152232a3d7c90f0f5d2426487892c910b243c442487b921e21ea438c90f10e1200e4a98802916f254c45b484f92a6213a400c951100122ce4a8890890eb254443a47af929a1eba3c0c9490f0122c64a3878090cf25143c04865927e1e02383c9350e0d126e458849a903b22cc24d425790ce095a40dc86504ad01ce40e8072902b206c0394813902a01ca405c81300e5006e405801a900f201c00d48099012006a402c8050035200e401801a92d325a43f144098f9a1022208c7cd0821102e3e6840a881f1f3420747d98f8e1f623f1c7c90fc518c63e586308c6b1f2c31a462d8f9618b2317c7cb0c5d18ce3e586328d371a1434d469d8d0a1a72251c05909453eae0298faa904301544104f2580a63c9278dc7431e353a863ea8ea09df7015c77d49318d1a24c277cc0451df13bd602c8ef492471d744914f1780aa3c5a782c7d31e093bae3ea8eea9dc30adc7704ed1857a3b4276bc0fd1dad0a7e02b829e89d3016427444eb80b213aa273c05909cd139602c84e48fd71f443f547e98fa21fa23f3c7d10fcd1fb63e887ec8503011c140441d8faa107231fc7d30c7d) (ReplayFast.packedGroup 6 0x44448f2491f8202164a35cc941123e1ae290fc55b0be2139290ec53f24371734260521980a212647df5217870e0a0a90ac13d07121e3a909c1f5232148463aa86c4812f05bc8564095812a025c391520f8be647ea906c1810be6188a905c6a3098548262a681f901890dae15b836aa40f1524062520583fa030a901c083017600c4260520183fa41da879c03d21e547fe01e817309f643ca8fec4990d661352055c08b0a4602aa8fdc181208947e602180f9010d15662ac85650e4547de45b88c2a3eb1d643f651f38eba15ca8f8c673129d131e25084c6a3df193c0e78eb4a3db0c6c1928722a3d708ac82251e98bc2051a8f3c10b06f604a27aec24d1eba183a8f2c1810be605728f1c169021a07a47ad81449edf3dbc30745f98bf2046c0ae4fab8ad23eaa8f0c1171041477e2b684e4a3bb0a8c12a8272a3b715b476651d98b4e18642ea4007918e3c8400384d2a3af0934777812aa3ab15b47e251d38a62174c26051d1811e030a8e7c741088a1f728e6c5e11731472e8e58bf3091a301a8e5c483090e2fba8e4c0991e0d421606f9084a38b1c748e251c787de45c25bac0d301452db65b68bc9180e0df45ba4b6381be2d8a8e2c31523660c4a8e1c52301d202ba8e0c167237f04240a251bd8f16088410d83d4a35f46ac62084f518992fb68d78bed17b146ee1be9068a37320ec09551b781ca46d604680a6a3671a34349908ca363061c2e7862896db46c45bc837716d946c61bc837b179946be15782a9178946b6020803f17a146ae27e84f918753d2e12a8f4aa35315140dc4b4181ca03b45a050b9906e42e28d3c03d00822dea8d2c39322e10d2e3b3834aa33b0394046919ca347042c7b851a1828e3d54307519f9052030a8cec0a7033f067c126519b89de204a8ccc2c90ddd45c6346869322e1465e7568886981b30346058523166946562af84e6a3271a5c5de519182d2051a8c7c8bb108d46360c68402972b01440268b94a3171e2434786910c0618042ad84e6981f462c3da87b7181d462e60887b9189d46263828632a30f1a3434982c305053b0e39784af1d85461611c91838ac6424276ec68d0d2213143238edca3031a343478fb712be45ba8bfc909102945f634786910be213a28bdc531098545a60229168a2f303f429a8598a2ef1a3434780790dd945d607e90e6a2e731343b48c02837303f42c941b5837206d4783517185820a0a8b7d16f176e123c5d9516f8922124c5f7516d8fee2a328b5c2c907f145a608880931e0d459e346868f010a1bb28b2c9071e5e102a8b1c1030b2d06b60d881ad007145863ac86790fd941261fc8403073e1ec4824814890332064307515f89e212642dd84d70c26231c47b515d8e7a1a9a8adc1810bea057a8acc1810bea189278fc2bd1e3d455e24e84c48a2f145c2bc51558bf61e3a8a9c85b106e04a28a8c2bb053d42c635f87be9df342c40ad441782f63be21b5c25904fd0b6e1b582db082d453e35682c30d4d45363a18314a29703ec0818542a293015402982448d3312bc34c514780660a0a8a2c68f2039450e29f85d4a28310e43ee47338e66338a89fc26d1fa51ad634386b4a27b05f40ae513b8ec6154289cc3550f5a219289bcdf71c1a11d4701513582fe0582899c36302260e6a898c34505e13fd61b2841690cf24544334fd3a1120d547fa492b8f7e1b8c3e182c90d1a253c3f58fa11f3e0f04496892b070a3f4c356512f9ef2240a34cc6990a4a44b64688918a2570b0c143512986aa21923b9c6e30f891db60c9904e8bcf1dcc3b68771112623ac1da85e707ae18243e151278fa244961ae878ea06b233c4418525206a0bc2891c2cd0811448635185d4a23f0d8c09983969dd30fbc774511d830e188a804c73d201140563ea9014a23717bc1e3c3c70f1d44662c8859901ee15f20a7c033005a053c835510180de01c41f591010259445e1bd826ea22b05fc3de86c50786444e0af9111823604643c7510f8a1a1d74810510d89a620ce4658832a2170b5414d8757066944260c085f502b9441e2dd81090259441636486ec9eef03b47bb8588a2070dac16d841aa203226c41e50ff89da126409590db096143f63598290a1f71acc14884d9119621f287cc03b01d2202a87bc5590e4614ce34f8533098515be35d856f09cd43d6072803b009a0424879d0a9102543c60c480f3210543be1c9813c84d709ac25a50ed9196212a521c5bb093212c22bdc12306f616ec2ea8399148515d62ba857a910b1d4c3f6434b902a22141a550eba18e21a2874c8a9104d439e29c8598a1cb03f42cb50e3828a005c14750e1a1b604aa86fc75b21bb11ac3f650218e86408286dc8a9107d43660418596a1af1b3425950d58f7a1bc2869c4f3102d14ee1ae83cc8a5714ac29d8722a1a30ab401f804d02d63c82867c2c90f7a1bca866c173021217840a450cb8b8a1e3a862c1670212082c09590c5018943261b4836307fd431e43a8290a0ff03c483f50c5907220b2861c6a30989430608e878ea17f042409550bd84ba0a0a85dc6a30de542e60948011014d42de3de8628a16b175c31150b3877a1e3a858c3c90f1d42be12d8280a15b042c09550ab908642a641b812aa14f004405450a584e6428e14990a190ea21a284fc871107942761d482550525426e24e894d0dc61312849c08b212542667ac882aa12f))) (q (q (ReplayFast.packedGroup 6 0x39641578e230d822fcc5fb8371244616cc08f8dbb24c235ec03680690542041c01a922909ca15140688cf3200248023e3c6c11fda1ec41f692611af601c403682a1003e00cc01a8bf317ee1ef493981131caa38dc69882a31c46430c72785bb24c61b8c3e3921706e2441c41a883f105223ec9378612a4c739549308d7b00e201b4034802d004e007c019803517e62fdc27384e90a8a175c7d686010c261e3c2b688f1023a33cc414926a8d833fb41f682a1006606340c283f71caa34c436092731c6e49c493152738d7e0a7a938c0350f6200b4013801f00662fcc5fb828321861b8c72784e923463eb48608dba8d833fb41fb83ed054200cc5fb8e59055e0aa47118e3704fe0a0c8ae829f0e7a0b3c36092589fdb0fb49308d7b00da01a4150810717e62fdc8998d311fda0fec6f7837106c61e3c08f8dbb03d2454e8a9824ca4df49846bd8069006a2fcc5fb85d70bbe139472b854523be1e3c679811f24d748046dd513397e62fdc08946c1862614bc36050498bbe484a1f6c02d004e007c019803517e62fdc1b483ed1c460a8c1578e371cb2412435f8faf09d141261f68e23055e39641b4839f24c235ec038806d0542041c5f98bf71ca244cc1f983ef0f7a044c3c78e551a6216b42f09049219a16ec4218e4f1eb249ba899c369005a009c00f803317e62fdc8998faf1dd944ce728839f24c235ec038806d020e39542f08149109623ec89985b70c1d44ce08392611af60e7c03685e10292210c45b88371eb20fb471182af1cb20da4899926f1c9e1264935826b80e201b488385bb04d549be034803517e62fdc26085210f1e047c6dd853f248e3262899c3ed17e62fdc899526d898a393a935cd31030a48b2776c18d0c4d0fb61b48bf317ee0fb4776878ea4d315b406c4eed9cb20aa471b83bf1c9a0e7c9308d7b022a047c6988dbb03fe3bb28aec27f22ba0a0a855c18d0c453bb603692611af6041c0a28843106e3bb41b881289ddb01b49308d7b020e0514420885910863d6403482a1006609fc16f8eed049a37ba776ceed24910fb61f690aaa4cf06343de862487db2fcc5fb81131a620e7c01a837124460fbc1f685b30b5a047c8618dbb1c9e499c3128e54a4cf49846bd806d020e00d488388351082052486681450bbe39440fe8e5723be33ca855cbf317ee044c6988369073e49846bd82a1020e00cc14186a30f1e393c2d9811f1b76499c0c681891caa37bc2dd81e92155499e9308d7b00e201b41508107006a100c37187bd1caa13a42dd8e510bc24122932c027003e3d4a854c613215223ca931c2a31c4547ee8fd8cf2a0034004416526197e62fdc888525f81b233ca838c29f1c6d0fa60b9803524b6041c095883f11f601c4034860f23ae185c2eb925d07d233cc72091df1ca217846bd811702fe41c46dd525d83e207ac6bd81171b75496e2db85bb0982393a92cc49d098121464288622a4af151448f52558a6a164a929c18b0c45494649b875b1e6a454419a524d81d2148c0545247811a02a28fac67323e9491627784d2a37f05a40f48f5b028d439e164808690a3439c0c592451b76491c6bd8851237e07f49268cf2a49f062c926c0f304a546fe42892451b76491c6bd810d21ce46fc06d810101e603e47298cf31932023c92680a92126207c2a2854d109a395c0cd862b0cf9493629185cd1c9d46fe42890e721ff062c12950c591362122428d2471af649146dd90e703ce09448628e5704460894679808f21fe39341d28e41075a38dc15d839f021a062c2db8fdb249a06643de8ed510a201147ce88391a620dc409750ffa48a36ec0f392471af604342db90ff2157059c85591bea49b112c72650c5a1ce079c9228dbb248e35ec08685b703aa07646988c9902ce02340958835108221348df893503360664329844b1c9a08848628cf2a497157c67952478b9e439c923924983b23262923d2451b7634c408590e7031616dc5f98bf70b9a19242e18e4f248e079c10f821b1cae33cc06e92491ca6247c2a29077222220b40af883902561e3c0b883bd1c81492606e85230a9a424a923c18b17e62fdc91e52458386439a822c2132089490e10c8252a47f022c06e80c4a18b0374862522b83ce094a8fdc32d1c99439e87390ff8b9e34c2873cdef21ce47ec72b81e7245616dc2e686411c9e19f491f8dbb241e43fc6bd8e5303e2158c679523f83ce2fcc5fb81e91af6060491ed11102b943fe0e6920f193235ec29181f1021243fc679856d1ca141c60f381e903da35ec8388e4ca477216c12650e79bde439c2e78d310b9a393c2e1922b0b6e48f491d8d7b009a04240958835108246fc91f8627248306346ff523f873e2fcc5fb8dff0f7a396427c90f305420abc71192231f3948ee5f98bf70302057c91d8e4d0f1e0ef423b8e40a47b37bc87385cf1a6248ac2db810723ad439e06d80e501da32648738e52a4770f1c0af518581ca037c64c918519e548ae5f98bf702ca48aa91cc10923ad48de2a2855f1ca2126491ac5e309a548ce1dc878ea4630b0c767522f8d5e0a428fdc1e703de07d48fd522b82de05d40b48d311c8235ec2e3810f245547ee6bd91fb1b7548b61648402a45742cc0af51a981be20b40f591a920ed434e02890d2a453007c0138086a44f09741b75225803a00940435223870e1e3a907c22b241d42e67ac90b8a443) (ReplayFast.packedGroup 6 0xcc72a85bb1dee1a8413e827f0ade4004767818f03b2408a800c5bb02ce013405b810701b643ca2b7c03304fe059c02680b7020e43cc00f803517e62fdc06d8ecf031237bc07280ed01be32647298cf305f2157c2b78faf8a56165213ecef70d2a34c45fb8bf3026a39441f68e4f0b76059c026803d016e00b400f837106c609f48838397107622ec79084b901b6148476780bb031232640728dee9def2fdc5f981351ca20fb47278d3102ce013401e80b700660a0c1b88363220e20ec7908ef7072d3dbe35786bf1c6e38a414a4ef7803e036c7678033050600d45f98bf7031237bc07680df1ca633cc911855f0b661392456c02d004e007c019907c87db00b4013801f006600d486186a31e2a0a0c1b1878e826b34c40b3804d007a02dc083802d004e007c0198035115a04d472a83ed1c9e430c351920b0b6e3c541418371025a450c41d853119323c8435ec0e91ca50fb62f08167009a00f405b8107005a00cc24c85bb097e441c1b882830d2a12d445a88b7118221041f68812897f178402680b7020e00b441a883b1182210479083ed89a647a406d8545017e079c92f4135915a04d4698803317e62fdc1f68e4f1df63bdc14184bf06c61af277dc13f004e007c06d8087031a062c7208e291bde0e9406f91fa9def1a5424c839f02ce013409f803d016e00cc4058073118222a425984b50a4216dc77b8efb053e42dc7144efb8d5e1b8c26b85d70c493bde1cf813f010206347208e29074a0a7c72686af065a135467985450a92165472948ad89e213b472a83ed1c9d04d66988167009a00f405b81351caa0fb472784991de222b47b785e31cae3ebc03988a91dee1a5425a85b71df6188a77bc0331dee0a0a7d7c027003e036c043818b1bde039407680df1932394c679856321c93dbe778804d016e041c013801f0292211c79080db010e3bee0c58dfe915b126402680b7020e009c00f85d7029222b442188470d5e22dc4638f2109a6036c2a28087031618746f786ef01ca03b434a8c991ca612cc29081b89de3013405b8107031a1ef49148eed01b6175c7784ef786c634c409a8e5517e62fdc25f86bd8d7a0e5a456c1490d8343b426b46bd86c600b4013801f00663ebc93344bf86c600b4013801f00662fcc5fb8f150f1d0fb6019803517e62fdc86186a305060d8c865413582ce041c0198035219a210c41b81351c9e430c35185b705060dc40964135a19a210c41b8167051a441c34a8371050502de5f98bf7022602dc72082a71c6e0a840198bf317ee04d414f83690f1e0e7c05b8e41054e38dc9308d7b00da01a40838bf317ee047c77b8dbb065a33cc0fe91d107cf22b40a2428d8b761264866918f096904d601a80b71c820ab471182b51cb204d48618e4f1a620a9c71b92611af601b435786bf1ca20a3472a86c10bc20f9c8af428d806a02dc72082ad1c460ad472c81352186393c1538e370d7e394424c803305420a3414186e30d5e188405b8e41056a39641568e2300660a8414186a104fe49846bd807100da041c0168027003e2fcc5fb85d71f5a135c167878f11960c4c08e884b1b76051c0f48def07d3062c8fc428d816e09aa09ac0b7026a09ae1b18396826b009c00f8033005a3c5469880b71c820ad472c82ad1c460a9c71b9261054209fc14186a10d4617541678313026a0a7c1b481cd024104d605b8e41055a388c15a8e590d46393c34a8027003e00cc0168f150b6e0a9c71b807117e62fdc35786bf0dc639443c78499023a12d46dd88b51152230441f84d7012e175c7ed8dee822b1af437840b785420fb408a813504d60a3405b81851a6102de08a8e59055e388c01982a1026a0a0c1f680b7097e09ac14681891bde39542db92611af601b4083812b07d220d472b884120910a363df83fe84d700cc08a8e59055e388c1508135050609fc39e82cf0626063405a9228826b00cc08a8e59055e388c013801f005a02dc78a8bf317ee488a08ac027003e00cc01680b71e2a0fb41508bf317ee04d469881151ca249cc71b82a31c46488c7f69121050504561f692611af60a8408a83711fda39542f082a107da3fb472a80b70b6e01c4036810707f61ec48544115824602dc2db83ed24c235ec038806d0542041c096883f11f60454727826b1caa1784307426b97ee06343de8eed1fda43241cd91450d461bba08ac10700da02dc2db812d107622ec9308d7b00e20a845fb84990d8212d472a8695031a1ef477686ef2192451205bd2611af600d405b8e5104d60dc41b1828d022a34c41cd90c31c9e1b0472a818d216d0456135836317e62fdc08a878e8d831784038806d220e16ec7b7428d816e0fb401986c084d70fb41508033006a2fcc5fb826b1cb20abc1548e231c6e09fc141915d1df61cf416783130e4614bc260426b816e39441f692611af601c41508033006a2fcc5fb8fed1caa1784135869520020a7c71b82a31c46430c7278499022634c42dd84b5116a230442084d7051a4332800c3ed1f920fea135d2611af60a84019803517e62fdc1418e23054638dc14f86af022634c4135926c9fdb06343de83fe84d7126403885e109ae230c41b88b704d51f1e26b91f709691b061508e59055238dc14f8efb0d8502de15080330f8e39641578e230d822fcc5fb81131fda09fc141915d0e7a0b3c92c8313016e48a27f6cd310f8e)) (q (ReplayFast.packedGroup 6 0x16846bd811703c9168602681f50a073c84194c85f0499047e13e8e51034204540168027003e00d490f811f01ee157c04384e701b206043ab86c5065a068c11f411f834204d408a8e5919e6047c6dd8def01be012c698803d016e00d40f28539243a46a472784f9102d09f60d08def026a045472c8d31007a02dc083805109e609f472983291af6045c0c08dbb2452036c07b90d321e633cc41685b724ba41dc2a7920d1cad0ca60168d31034237bc13e8e53026a045472c80b7020e009c00f803317e62fdc18b832901b6039477d80df010e32640a28cf3031a21244218e4110f620dc094837106f6388c76b827f05f215647d7832f0a050ca60d08def04fa394c18b8d31022a39642798051026a00f405b8328862f079c01681f524ba395c679856301ee036213ec1151cb213cc02881a11bde04d4698803d016e041c07690d310163c8442e8841107604a41b8827d1af60c5c09a81151cb234c401e80b7034237bc07690d310ba13cc02881071e4220ec094837104fa35ec0f4826b9b76047e08f811d04d5140e71b849b8d660a5213ec1a11bde03b409a81171b7609f41264329901621040838317828a0e7c02880b7022a396427981351a6200f4790883b020e04a41b883d91f36390213ec1ed1c9a24b46ff41a1a4c235ec02681151cb209f472984fd0316182409a8d31007a02dc0838027003e2fcc5fb91f9010e326406d80f321f23c844098cf310522104426883b1eb23bdc04581fd240242b409480a9249a051c0cd86530f3e166c4ab414f811a03a47b4924c826b34c40b383ec822b34c40138115026a05bc0b98def07d2395209ac1151fe234c401e80b7020e009c00f814f026a39541f48def0342021c31380db01e203f42eb8cf31ca6497418b89351af6045c2fa8dbb1ca2023c2778fff240d0c5e4218837025616dc31441a1804e0fa49204135829e045469880b7020e00d4860812b106a20ec43a88bb026a14840d08e4f09ee290c25c84b11ca21a5400c8f1f0dde48bc71b42ef82fa06247144135826a04546988ff1006a430418b802d0176053c177873d0de50c5e05b810701b603f48ff8e5285df0b3c18741a1820e00d4860812b107e23ec7f880b7004e14d472991ff09f6038c06d80ed19e6183c8418def0bae05f46bd85df0bc2395c8ea8e50829f04546988035029e16dc0d08e550b76393c29f84c08343009c0d0414f822a009c0a78e5503430fa43de8dfe829f041c698812b107e23ec3d88115006a053c72786170c2213c427d85d71ca2394c27485350dc6130a0a7cd31020e04ac41f88fb0f623daa08acd3117e62fdc08a81671135045664c883d1a62041c013801f0256068406d806b01ca03a406e8def1ca633cc13e80871caa05f40c48115029e394208acd7b107e23ec41a8841007a041c016803517e62fdc2f091e9219a0c5c30981e71c5212643d880d9022a0ca487b8e4e829f00b4013801f006a157c27280d90446053a0d0cc99107a041c698812b1076209441a884d10823fc409a8e23007a02dc0168027003e00cc01a8bf117e62fdc87990490a423bb48ff84f709e2393c72884c109863c5434f91110f1e35ec08e83691b7649cc0468e37014e095417782e3100e140c2929035119a228c24d85a10b46051c0a48f2d03413bb66988c99107a41242908ff1020e02dc879812b106a210401a8e551dda486c7274eed820e00d45f98bf709da13d47288e5304fa487c8888def1cae35ec80092130f7a175c7765049820e04ac41d882517e62fdc824483d9fe234c401e80b7006a2fcc5fb85b7107a39540b985bb1c9e130429085311ca603a427d88131eb24126054808d1ded3fc6026907d1af520f62db81351c4634c45f98bf7107a226e8888d7a907b02dc0838033027e059c7f887b10f7a39041bd8129107620f444d83eb073e3bec7148dff24e6434413e8e5109de394a7f8c167007a041c7f88def01ca4124094837b1f723902824c04d016e00d441a883b10823c8431490491ca213b42778e4f1ca614c426050c18b76496c29f8e4e897f1ec41fd431789e212fa186c30d0e220c5a83ec033006a0144027907d1ca238dc0ab86bf09d141f6028804f1ca249cc71b4f6f81da05bc05b8107005a16ec87991d700a2012c0f381ef1ca212b667992691cad04d609a83eda4c235ea135cbf317ee1e3a09acd31016e041c00f803517e62fdc09f8167026a39441f68e4f04d613dc27a8e551ca6487c72b827d1bde12b4767818d2092212443d907d19e6157c7b784e6a0fb059c27b8e55003e041c01a84f51ca6487c72b827d1bde12b47679049108e20bc0358bf317ee165c2a292011def36ec778c11f218112b60fa84f51ca601ac0b380f701fa33cc64c808b247601ac7ac8837015212b4095427d83164992135cbf717e604d472883ed1c9e34c40b3804d007a02dc013803304fa3bdc04080db1016205c42088231de240046f791f9020203cc64c8e5319e602ac16f826b04fd3bc60168027003e00cc5f98bf70f7a3bc4776839f1f5a488c1ff4ef782ce013401e80b7003e3b3c82488471dee3c82824c18b1bde0634800c13f020e00d48008e570be213a48ef86bf19e638a492e8144a00304fc0fa9213028a175c1cf8ed11c513bde0c58def01da037c7298cf30adf157c2cb427d97ee2fcc09a8e5107da393c698813f003e) (ReplayFast.packedGroup 6 0x5b400c81070ade04ac41a8841075515be01a85bb24b614c472743ab829639540b6819f1bde04540428083020e48ac0a3414b829639040b5819f1bde006409f8115010a020c083802d004e007c0198253034621440f38dbb1f5a051c42188471eb220bc1d585a1044615bc30345a19b7633cc122808f0cea247c2909249097f037405443ab83ce0884679808f03b2326406e80a9018a148492b414b833e37bc00c81150106041c5f98bf70296393475f82170442079c67983ab028e12b60b381131a610eae08a80831b76023c423882f03b2326406e80c50a8a165a0a5c115057638dc1608e2304aa02dc1d6814b06633cdc424414b820e05240a5816703fe34c40888dba8033394c00c8167226634c208fc1d51a61006600c8d31033e07546f7402185f21c8a00cc19f1bde02dc08380350042047c07480e3193233cc84881e7042a088c11081471b76395c72688491086211c43d8837118e0cc471b83ad052a0a3c357801909ce394413ec5472489047e010804d04fa210c4238837007a02dc18b8f21023e393a13ec021033e37bc08a8083005a184449a411f822a041c01a84fd09de396472882c30592139c7118e410dca0dec26285b70259008601e804d022a02dc0838035023e21bc13e8021062e3c844218e4f09fa20dc72c82bd05860b2471b8e231c8209541bd8273025a1a542db84c484fb03a413e8c988663045415d82b71c82479c711427d833e07646f7411f833e37bc423802101d24922010c107029224d42a2803d04d6013408a8083016e00b40fe811f19e6394427785e5027e136435780211c6e38a435982c91cb100861cf808501060084196883c833f09ac083819103d246444248843108e21ec41b88c704fa33cc1d58e53033e01ac19884bf095a393a198c0e51932091c09f8115010602dc5f98bf70662461472684771c820aec1608e371c460eb42c6c255051d0cc601680d9047e0cc41958fae897f158c91b8e56895b00d429891d3098234c42db80968757041c07691be862f010427a8f2084fb037c0cfc107237d05360cf80a8826b009c00f8187010d04568998114823f079c10081fd0959045613e814d02fa04540258cf301e648a208acd3104fa045c6dd814d023e39541d58317022a396427f8135007a02dc01a88131eb212fc07c925b1932148492344bf84fa05340be92288373080c903414d862e09f408b8dbb022a396408f8e5509fe04d469880b7020e37bc0a68e530372393c2dd8f6f1ee243cc04087b10f76013c7208e37078610020dcc1171b7613fc05b8107037243cc8eb8051009607bc7288cf31cae17f48ea41b9822e36ec27f803d016e00d492d90c10a42326404680a91046209c7ac90d311c2216c7288589049a15140f784e50bfa395a0a6c27d022e0794698827d062e045472c811f1caa13fc09a80b7020e00b4013801f01fa06e472785bb21e601440258e5119e6157c043814d01b106e669880b7020e00d429a925b21e6014402581b92496394218bc27d023e3954698803507560c5c6f780e52182326218bc17d24ca076418b43ab822a396408f8e5509fe04d46988107025620fc47d87b50c2d0e8611a9182862f1af464c42ef8abe139213ec1151cb2047c72a84ff026a34c405b8107006a35ec026827d1c9e16ec87982ef0bae177c2f08e5703423942177c4ff0f6a42a213ecd7b009a045472c811f1caa13fc09a8d31007a02dc08383ab05de37bc1d0812b04fa20d47298841062e24d21d0c4ff075601341d084ff007a02dc01a925b218214842988c991ca6039487c90d31e42230441188dd11ee02a42c68615002a1b4c26b43a18b6e13fc1d5804d007a02dc08380351ca2496486085311932394c07283a121f23c847208841107623dc0a481290c2a0e7c1b884be8757013401e80b7020e00d42eb85df0bc2395c72884e5034215142ad881721e6394c46e925b0a421622177d24905de35ec02681151cb2047c72a84ff026a34c401e80b7020e00d41d08e41031248a406d80f3102643cc6798f590b410e8627f803d016e041c01a8bf517e21eec85485b70b7a16e492d84c50d2a0e842988e528743013407490f9102a210448481490dba1b841d083a907561d2435c42ef9af6013408a8e59023e395427f81351a6202dc083803505de43344218841106e04ac0ec8c9921f2394c298925a85df0bbc92445e5919601ca177c033022a39641cf86131af6047c72a81351a620bbc2f280e901ba394c6799265065a062441ece4d074a39022f2c04d0bca13fc01e80b7005a202c460884109b224d42a2861183ce184492f42ef873e35ec02681151cb2047c72a84ff026a34c401e80b7020e38a4177926507f2394c1b880e91f65184e35786b320e118460fe81c31b75179627f803d016e041c01a80db01f203cc86990f3193233cc41185a1a4b6022c29080a8864f0c9c391427d81da20620d0c4e50ab6477c72980e319e5047e08a8e59023e394c27e81a11bde03b413e8e510c1204d4698803d016e00d430984e50a8a16846bd8117030236ec914861119e6012c92e8fff20ed16860768e51007a02dc083803517ea2fc4026880b1e4243cc420883b02521e7c2d08e5723be33cc92e8147028a166c3d685e506aa22c22d0c0ed0b41184e07685f50be235ec2d08e568c2303c46f780ed1a6200f405b856d1cae)))) (q (q (q (ReplayFast.packedGroup 6 0x49bc327500f91fe403a944c7ff16154a0e9418665a512199432e8ab6a5132bc432d8abea50f10845275285a50a293c2168a28a50b10bc2188a08a50727f44f9865913d14a063fa87fb162149fe2118a28a4fb19ac3f545118fa21d6c288527b8cde253a93cc6511f9d49de33b87eaa4eb1ffc54652738ffe2baa938c7ff149549be326926d8ff61ffc584526b8cd61f9a3b6c44d0ed93c3e1af84371e1d49a62838193089a196c49f526588d21fb2931c19323b5417e084816720bd498621e86129e1f118478751298f4644a27a6c80302ce3d32904c75b21b922161668423089a4822235c46b0cf2221286ec67721b9497e2218a36a40f194431650118d1a20f41af85b12022481c0d782771f593ef62ce8fbca4bb01d401c525b83de454a3d0c6870f41495e02c8fad22aa04827b2c17f1e451df638d878e8deb0d6c3cb86f485bb0d7c16e8f648e071c0c3be84088deb166c37a524d8d2e12ca7b2c35f1ec91af625786bca4971a843a2503d8f5a40f22c4c4fd0b11106622f8418a09712bc82546f58f5a1bd21c0c3d90701492602b80590d914916390831090c321841395241a3b607bc4a4523b818a48e67b0824c829b0234072814ca46f1cec353505fa0be05128a9c10b02de454a777ceef049948be01e80410b81479e0c991e6a457064c8ed88a7209d3e0601a80371f013a9e753869ca09717048258123014a079290ec7cd06b63c9c3d68eb28ebf12bc3cd86850a0a1ca47bc88cf122a25443af8524819b0334082521b88963fea896d12d209548662d7878e86d30da401c4f1386d60d9c7894633914218cc380894285ab0d8416a52178f9a240448389431e5e1c0c208503b832624fa16ac2d120750a6e16a829b04c948563ad84670fd948262ce81930a0a3e6c74e520789821ab2902c035037547fe77881baa05f1e8c81751fd81f602ea8fdcdfb1b5208046ae51f98e6e24528f4c27506293f5e08b856e886b10d47eb51e78b3a196c2838634a3bf020c04084008a5f14bc2a08722a3a71e6c25791d323b716742828632a3af219448951d3a25e1a728e2c2c50801184e22d8612a37f13048a651bb893e1302899c45f226546a63718fc9233f1aa4355849d0e76130205bc4fd016d463e0c3813c89c301642708038a30b33f42a78e6c962b0b1c1a846d38da62c528c1c59d0c65458602a80530485457e0818350a29f03d41a8514d8d5a453c13f4f1d8eba3c728a1c2d708be1072899c2d71dd5448e087815ca2430d6c0c9859f1d663fea88bc04700fe011403e8ec5073940ee13a826490230b24379471988421c9c88b88112229117681d871908b9445e13682cd226142363a1914d211a0c4a88ac357084e448a883c68f0f1d416e347905aa0231f5480849458d1e2512050c71f01410f9e0fb83e6a1fb05a491c50fba2fa1e3a87bc4ed243104560b58114a1eb061490a400780a2001a878c16f23ad43be347911485bb1f5416e44a580b21292499c72912653cb627a8f2c9caf13ec72b44b189e212c219dc1fd067543ae08691be8373038c0dc428d89e20a32874c08f240943560b490f49f7b1e6c7de4efb89e23bea428c05510a143460b891e6a197038c90350c981c64822862c4f923f943060b691e88157038c05550bf854646ea85dc16f0255424e06e9092a1530b248785095855243f283ec2ad222d410e16490d49ee31ff482142578d16095a40dc68b10352076344881c9daf03ec7b848ad85863b5a09bc137115941c61609216a0d30b0c85d4fed85923fb2833c2bd24e541261519068a06b1c2c8e25001845e476a7fac18521dd14ee1f7853a8d6b1d3c35a4ff181ba42527ecc2bf20cd24d60b3893492530b144944fb388d24582770c0471dc13ebe3ae80d70679028677880a10375117622e8ff492af0d8c4ab4f399e123ce40d5841a9f3722944068632849f09441278086888311043ee4f41858a3d027b8c2bf05fa0d427b7c2bf04fd3dae16386f29ea7250444883b29e6f13ec077880a9e5b03a429184b921d202ba78fc5cb0f1d3bee2ed854709a53bde35382809ddb0954138432f85b20cbc04e4edf81ee158c1178ecc9db71d742bb4ed78d460a0a72bc54d0b1112c62ed8614801f010445c8817001e12c246dc8db0b11394638c87210af939360f591d090c321c4430426b81fa09aa71bc2c71e6138a6050809f0e451aee08085988abb1aec2ae84e697ef0dec8ee4bf586561c8a521c25521d647724abc361007124b601b828091c309348cf885891bb12748e948b18ac6226e07b859290a305f47a9483d8faa3f62413c75b08d61fa2372cfb51db61b860d781ab1e0d1af6280852487cf037c41680c88677480408683e686670cec38c83328d731a1c3a489048c270d9478746118d221a3426245bd81e63b322dcc4f50932151c91a45a182ce42fa2b7c17f0782056a25fcf21095b23dc30a43ed8aea253492c8edf0eaa15e21d5cf59248d09ae29a80ba8343205c41680c2803300641f6419f81b2151487d401997e62fdc2568018822b0fac8628144816f45fc36e40198032175c08a8085016e214472a414b89ca4844274411f811612fa05bc26b0032177c72b85e11ca200d408a85d709ca156c72984fb23be33cc2a281a1009a04fc05b810703fa41dc4168845102e051401f8e2305820adc7144019833e37bc08f814b1caa) (ReplayFast.packedGroup 6 0xb348bf5079a3462c3c83c88a5225a2a3c22784090842108c8b08a4ca3473ff4452912d151e3c9c8bfd1cf144d45862208a26a0f344b4547835b14d241e449b8b0ea2770b0c140512d9e1a438e58790798fee2c1a6b0c1431ac13d1e2cd8f46a097024c01c502ba03218c456685050c8e2aa2490c7d324311d3e133901687fb1d3c26886870e0e0ff449088d322761ad280fc4551ffb24dc5344d45808e01141cc46c584ee3b846a286c48637013c18d4f4b8b3e064c31a4f0183c6150a759c79115a116f610a85bc9d1f0bcc07382f09273196c49c42e38e0a0b8a656d1f11575259632b8ada92733bf47c648a7914e479a472c7ad127117062ce84af0b811f263e487510a022454451896520561022293c5050b3a1cbc25787c90d0a30d44a48fbd120624047bc88cf122a23944a885270a4a1d342e082af09fa03a40b98cac9d1312bc89690169d0b21bc44c4e3f8f920d6c7598f009c631ff45834e298f9a0d6c0a187ad1ff936be2ce904a9a8b0b0c3794d078be61882171c2e30a4d32b68bf86de986b25248979016925338a48ff48e181fe0d42295d0510b41100e33c894e872311a43f5431b85463d2a121c84510f2438a0e3c08b0185008e249847f091612441238e5f1cfa3a1429581e70046036c07d80f5195a341c120808b038e35140b788e08047091c8b081e7058a24a474680ed00463a3c0bb84fb049a216c42e883711ea090c6a2840306e20e440bf831a880704c409485bb02123a246ca80491ee50e460bb824d10ba23d420187b10c2e16ec8418e888487071c1c89079047e1ec420b85b70c2d008e1239161058a008c7728d448047063474680ed048e45840f382c5007a05bc126885910be20a461a802323463a2427a8087008e0c7c7188e3f0546013c7904023a2c2079c6838243019236bc2fa80870046139261ac859105206340f382c50a8a035c68380c50116021c0218cac9253091c8b081e7058a30d4619892906a232b416782df060603947728d4502de093442d8f59014e407c04585211a0e15642ca52c381ca140a295c47f0926397c2958e9908fe122c742852b25861fc43fb8445161114ae23f84911cfa122c74284931cbe0b140f08d4502de30d4619852b06e210fc96392c91b2a0424094883710b64b2c12681f1229e341a965c0db06a14b26888815aa58f11fc2458e85092239f42498e5f0a56110c1f787eb258b4a0458687f1161d14ae16281e107f2100c29581e3195914ae0e7852aa347012402980f51e813a2e2f7878e8a5703941cf8d45186a30cc6e991e31b2a0ef41e18e3f0a561e3c88885ef02b914ae3d8816f007a30d46198e8f23463a247cc923d0bae0124747804f00aa1ec461a8c330f1e1efc8aa85b11c6e3a2c8618e8d09de38c415184be863736540b2824703ce090c06b8325063e0c6c71f92c5258e30d461980ed01ca3a34656852b20fd4b1e084824d21e221642dd88411d12051c86085d71f8a3a2a962c109009a00f418082fb195a38c407282a3049a43c442c885d1082205c3058146a58711fc2488e7d02fe36542458e850fd627f40f481cf1ba54b0607d8350a57f2544257912ca57b10b489f529d900e214c0cc441985ae069c20c4fe9a00e10cc136929d12b13f7621b813b1fd13da616b8fdc90333da48db4003a342000c40c47338ca61cca95dc10921e54ae62828914a56f3c0c1b586c494870a8c521524d89f2493272bc0e31cad06e604781b8a1d3038487450178f36405a4a8c79b12a11a6e398869aa153014c854507184ba41c22bdc3d70af5067e154819ea56b192c5684f7d8e621a6c1368f7ca56705bc87952b18e121f9a957d0050e0d4ab61508290a5571d945f852a985860e72953c7e71da61faa477c8ef0a4d4a9606b8eae8c67115431950978212425a951c42106fd40b624e84c291ff227c47f902ca34305b48d0502da05a18d2950c7cd059a1cac48a5299a282228a937c17b02bd4626937926a9e27009c94c463386b61f2c0c98f130c664622795cf2b08114a7e3468afc9e573cac3ec49398cae24e294ec88906fd4a6e24e8edaa53301dc09e5297858a3b9290bc4dd094d47e62ce859b15a546268c48410a2831f34166850123f124e622a835b0f9a16740c98f130c6a1c143808eb312713c4e22a835b0326485a775c6ad1e26453221cc4391dd61c448a052959dc20f428cbc357059a09b4207919707054a4e4a189010c59219e3e486870e9a219a948cead12254a3e22187dc8a3b1fa43f587590cf9146e3c683690a3618fa0d8c1b10a3a18fa946c65513dd4a2e71481e4a4fb2aac55e858116114856335921486d30d9c1b441a9a4fa49ac0d4926e88831d04220526f8e2e49ba944c67121bd49f693e8ed324d549d61c5878ea4e7227c38183fca4e3073c31f526f8b5e19ac31f526d808e01141cd4791a4da19143c8522b9d5a4452891c17b22451e463fa87ff16163c343fa87909d5711947554a49895e29223d1c66315a51e463c892888f4311349154791a4ea1e8c94587910f9a4a3449b92730b3a49bc93883570ffe299c2228a251e4e228445287a1101a2bfc93c8948a4df49bc3ff8aa6a51b1e8c221928a8f474a2c93a87dd0e821c2475a87910f9a4a343ff8a67144a2bac57b87a306b63c9c2ce86851d654a3693787e908d21ffc5128aeb154e22144fb528b8b6e)) (q (ReplayFast.packedGroup 6 0xae414f445f94aa015c389871d08be3d1452ac78b247525de6a2897694732e1c0fe8b4e942b173c3114a0f808a1a4c3488099022200e24e3c68d0d1e01fc37646e58dca3dc24e2c2cd1e55251e75689468dcb1b9422191a30d1a473c5f38693050a29445e4929e93032c3c58a49798d1e1a4c15e829e8dcb1b9460b8be7180e25e44c089c51f1240aa4e2c3d117ce2714603897912ee40aa4e2c78b0e3a106c60389790d1e35141ca839703663af476e498193022e345f38c0707a211b410e8491177526064c08be7180e0f443c5868d0d1e1a4c1d48bdf053e3af415e8395185a1f0452a498197ce0f64603497980aa015c62146e597ce1a3458c86e5004e01dc7ca897916da04f432589c7086610a47d989808dcb2c6437291cf138a25dc5078423205628e24e2c42d084225c48158a148dcb1b944e28a5b084240ac54c46e5885e10c421289770dc92c661e8868f17ce1e2c1ca8ebd0e261c74346869316ea01e40298281066e473c4af8b1896eb1e2c38e901508362dd42128a978ffa2a5a5bac78b0e3a405420d83d10d1e2f9c1ca8ebd0e262dd454c91cf1f863f7c19b8335044211b25bad01517ce1e2c1cb839508462dd48e78fc303aa3f7a5bacbe70f16351488f8f0707a21a3c1ca8ebd072e1c6c38e870b146202cc7bf831316ea0c843f18c0917c20ea45c7501597ce1e2c6a2839702223c1c1e8868f072a3af404c83d10e261c7437081a508da0cf276ec7e318852f261ec826d1791310e5c683a917bd2f9e7b88edd20292efe5f38c4297632ec45df4c4d8d1a1a448bd4be7989a1acc5f34bb197621acc5e1528189f213fc61e527997a247745f1526d8d1e1a4c8a8525d89ce30e25e9cc390d2e2f4a91dc1b32285481e7ce83faa02b1a4c34690150582481c1405231858a457a80acb0b202a0b148e583d10e161ff43ff8b1107224a3c7ce5015a40e472c80a90dd161548660ed87dca1bb0d1451550158d1a300c80a8afc995b32b45e141b78912122c5d941b3836606dc7834fb38e3a1e2c385841b038a437258bcb171f66295a815c71d0f1640aa903d1cf1ee115be0bf92290add47fe1108ebea3ef0f445364f719ee22c428e5c68d0d1e3eda8e4c69b252244528d1d1cf1455464e16386eea2ff1c2c0f187dc9f871a343498fc297ab2f54597852317a13db67b68433085628e2180c3010396413422346e58e261c6c3c5870b147225e43728a0ea2832ce460d8523184544b65968bb305d22eba871c6930d2201ec92e50dd862a25cc4b886e0a0f32e145a681f117352e865ce8ba105d22caa606c3e5181940ae370841aa03f12a42ea44698a0e11a280acbc70d2e2fe2805c68f0d2217d42744f5381fe3d4a5e2cbc50d2e2f8a1e7c78b079e0c748474cada3262eba5ecc1d1037a3dfa369c35710c90f461e8868f0d1a1b4c37591c707de2c3c1648b0b15fa29443fe8b11239e28ac1a8834504da2f1a369c3d116161a343478afd160a1b343fe87ff16220e448e783ef238e28ac528826d17b10f463c586d322ce2c3c65683cd07a23d4c8c04e8587d63a1482449f98d1e27e2369cb0b0e162c643ee87c10da6304424881db17851b4e34786d30dae1b3458e46d38d1a1a3c3694b198f822be2369c6d316313ff63c58321063e0f327efd1cb17762edc2408bb29f9b1a3434982fb1f870afc1404fb384da28b27a9c21d04a53c2e1ab879d059a09b47d48f8f06fd20665de8b3d174a03940b788189d6f1f14607cc0f072138c608b91c8995b1a3434782bd0dd92c3e346868f161b020c3764b079fbe165a52cceb30721295652c8a530d9e2952580d26d20292be69408b0e95db1e441c84adb8b5e29a2566c75324912aee27492a49553011c9184a8fa2b617d401a84e4825b04b400b827294d3015402c8606949b448c81f4a279e1603121b3c3670f1d27e634884e692cb1fec1c845098a1218d249fc08b247524ce1d482928fc7043c80546c584ea1b123bec3d91ea50ede22a83b68c7f47dc26b44118fa61df431f439187222bb471884108e8f19ac76547078f4a1f8a235c3690f1d10463228b0c87fb16747e64391a1c638c4586912d151e1f341c887250e821ce439f8a2715f22c1c55482cd0d0a14142088abb0e8e2b6c1fe859f13f23ecc2358a690e0e0d6c3d689430f36192c5664747995a10467188b0d07221cfc55485050e722be4342912d151e1d0451382cd160e1c2483c880d0e964504451874715b643744fc81930cb618d43bf901f08211d1e1c88e31161a1ce457c86850e7e2aa48968a8f0f9a1d0451382cd160e194c49984cb09a23f0c58044698cb618c21c8ce31161a0e448bf43fd95b6167c83c880d225a2a3c0c989650c690e468968a8f149a38c458683910e0214142838aa91576191c8f88acd15b6167490e8ffc87231d1c49f89f9225a2a3c16687cd160e1cac75b891511463c9c53484691f660e4479a92771576194458083fd15b53ade83c880d0d0e1dec58092071f9d24fe8968a8f08460b340c9844d1d3a228c49f92a1160d24fe8968a8f0d0e1dec5809279127d1d1e5838e31161a1d1c8968a8f20f2203423589f903261f9c328902a949b38c45268b0c88d71d2c3a48abb08d62c02526d28f0c9629343cf8acc8def064c21286f71d6d1bbe347868d0ddd45864ad8f790d3541e683c8e31161941e68968a8f20f2) (ReplayFast.packedGroup 6 0x2702267c82b01b6204c26680f702022d7c5de81f1038d1336346868f09d630ea013cbe303a62e440b383e50212013c01e87130e3a009c5fc83350ade2d7c073881310861e2c3c1868f0da2051c2eb8897094a30fc61c823909de133c2668c3b0ac627aa368c899187e08040fa8ba5177a07042448c1a8adf039c41581c70416226461f402783a62e44415802716be037436881c6804f009c0c1c321185d009e5f181d31722059c1f2804f10ee210c01e83ad051e470412a81ff041a2f445d28c3f008e060c76f80271025074e41586df185e074c5fc8a39058a05fc02a856f010e079c10e823300862ef45af8b3d0db2071a51cc68f0d2203d408180fb16be30ec59e8ff10a8a152492e41d38dbe30bc0bf8be3009e00f4389871d0d1e1a4419f82a5066e08cc51c81d301a203cc07b84e7177a30ec61c816f2335074e0bf86df185e1c74389833f066e08cc51c8be3054a013c01e8a73177a05bc0e9881294e705fc36f8c2f0e3a1c4c19f83370466094a51cc0db01d6094c5de41d38d1a1a3c1f081d289d713ec8d784eb18791b7e36f87130e3a112419a49738436094a36fc4490e261b7c3f481b28dbf1f8461f82c502fe10d45f1804f124e00f41fc8401147230ec4b986df187a05cc27d83e510251b7e61d87b122fa1ef461c8c41235e1acc15487630dbd28e60bf82c50802472c08187bf245217cc0af49738f161a3434980ed01d22ef459e8fd91d8110d65f1871314720f04617843512e5126e076824c886b0e7c43b87890f161e0c346868f086a01b40b98c3d21f630e424d8c4109d71ef48cc4435878230bc1cf8877007a1a3434983e514e631041f0846f051e09545e8804722e20b04140838f086a306c2758b5f01c203745ba44eb80aa1a3c3488e31174a101c54586b3187215b42fe84ea94e72d3c0bf8055073e21dc53982c9008e021a5bacb3d1fb22fe21f2c68d0d260a8c15282a917a22fe46208fcd1fb20f9459e4b4f8d1a1a3c5a782a903a52d3e06d839f009e21dc346868f10260f846209199238e29ce2c68bd094730e7c5f1804f10ee210c01e878b0f061a3c5c883d502ce04248e081490bae1b945fc82a5112e30fc51c889901b612944098c39099e41d244cc1e71132094c5af81f1177928e60b381090292175c3c587830d1e06342528c3d219a30e244cc1e704a62ef407581e910262e9476f8c3b20022e2244bc5d70d1e1a442f184e918711b965ba86d183ce07c48438bbc89630b143478693053e0c741e1831f073e30bc5c88b5f04124702237c04f0552204a1f5c04f009a2f8c1e18b9087cb048c60d83e5058a02942458bbd01fe0fac81a835087d71a3434783ef0dd50f9616288f318361e2c2458bbd031203fc1fc8ec5222e471455481830f621ef461c8c3d096230fc30a85d70bc22e4410f816083071a34160868f0306074e7db8c40830746ac279810307c9009e0748c3a800b0a9c027868d0d26009c02286d108de28e43728491177a03fc0c181d307d6225c44c8875051e001412a8f2117a20afc7ec8b3d01ba2d7c02980868dcb05940ba816b177a2e440878055169e1b92538c04f17a246b412a8f3c88df1b440138045054e013c38d871d0d1a1a4c1cf83a907462e446178055021e1f8c783846f03ce08cc11480a3177a2d7c5d28fd902ea1b648e891ad1ffd1b4601383d705121a343478a39171a2e4484783a9171e31043e08a710da229ca5c7c68d0d1e257a5c6c04500aa05ec1f08c41232638dc3e1900b18762e262778c388db3037c5ba4027804e12445de43e1a50213cc1a1d00b1871009e1eb8b870db20ea45c88b7b17a20dec12a8171234e0a9c144804f08de007c013810702fa28e40948835107621d4437829124f20d0c1f08f211c6e1b446204b878f163f341cb91b28db32dec0b891a7054e0a240278bd104aa0dec147887710ea21ac44b927907d60d0c5c3880b0db23102434c1d51779074e1b891b317a20dec0e943e181fe0d0c1f08868970f1ec48c9486998760a9c02783eb112e226443a828f000a09547908bd109de011c15f83e59d9e30e21f0c0ff054e013c1d483e108de2e4400f8027020e043c5bd91a7025220ec7908e9f235d0d0e15383e517a209542478bf909220d0c5de887512ee0a3c5c883a302fa3d4c617434389222ef41a18b5f01ba2cf42428b1888df0e7c1d483a3172230bc0be821d02b5074e1bb8b7b03a6306a1a1c491177a21a41a1889707ca2f4403382a7064230bc1d1846f07d6306c1bd81d316f50d0e1f2834296eb0c845af4b4f84363cca1f2c3e517f203ac0738481177a2cf458cc1d718350f967e6848518350d0e1f28bd120920d0c51c8bf8962b076459e4a398f621a347b587b71881280e0b7812893c73f0c4ecc2df014d27469368a55181612345fc49c1894a30e24bbc2a707520a3a4b9cc3f0fda25c63f081b28dcb01145ec445f8d9e0e4221cca3903d207ac5a543d18e261c740298057067906ce7b886e523ee06cc22583d08367473c8fb86e508922f9c3c5868d0d2610e41428451036625dc22f89d887a31b9423c91f70dca11245f383d10e261c74228847f08fa278c5db8bef14aa0cf45ed821b075a2e220d9c71d0f161b94224841d23ee2f9c22889c1179225cc4e889710365270634689c108be280a372c6e523ed296e346868f12be1f0252ac68f0d26))) (q (q (ReplayFast.packedGroup 6 0x302c0b8803d00aa072c006883b000a002c5af804b102621ac10a8bd106f643440948ba5020e005c1378301167a0bb40e78c1a86031a4c3488043209508560498c3b000a072c0138c0b02e2002c5af800d1076048c3c5821506e20e5c094810b039e2e9210ac02702462e1c5fc804b181605c401e868d0d26461c1428c4105be0d2a005c09318760014006883b039601540138c0b02e200f43468693042a2fe40058bd1008e38c45d2810b02520dc41bc8ef3230e0a1460d8be318820b7c183846f167a3d640e9400b801a20ec10a8bf9012630ec00281cb00aa009c6058171007a0dec8688129174a002c00b8e311026010c4358b3d05d209ba10ac055004e302c0b88123170e2f441bd90d102522e940838e31044e01f47fe815a800b009c60580ef01c62fe45af80050429003604983eb0019085618f8be2801b00f40498c3b0396009c60581711e42014461c800d001221bc41288df02461a3c34884e70a8a162c10a907d014e2f4459e8b8703b2078c7ef421580962d7c0278be3068a0c7c5fc41cb89f613bc1a18c3c83432e1c2478bf88127009c091878b01260e645c383e117f1024e04981a11779024e0e58ba50216009c6058171012604a441a884d0e261c6c3478691020208540028be314aa0f3c0be8ffd04a62d7c0f3821f02b24994047819b187e2aec559421586022f440e58ba50216009c6058171012604a441d882517f2085459e83e585d2074a10acbf9004e302c0eb821487c3123c605430183962e940858027181605c4049812910762094091868d0d262e1c1428bf905be074c59e8307042b120460d41d3811a039c053409383962e940138c0b012605c4091803d0f121e2c3c1868d0d1e1a4c348837b06f22f4460d8047170e461c7ca82851de60c1c5fc8c4105be2f8c59e80e7009e46d4411881721a60f8461c91951f61072e0d081c31779068601384911815024e346868f05420ad43768c40804f009c5fc84350386074a013c1d3004e20dc346869303422cf402180931fb2072c5e88c1b06fa06fc5de816f0252041c0848f0700aa2e420d0c1d3004e3d641f2821516be022c05382df1f862f4417681a0842b0f9418091cb1882074c013883700a613ac04c8bd1055e08545de816f0252041c0848f07172201f411383e102b60c7c1cf8a7117c50f960e980e501ba2ef45af821583120854799430183a60dc48b88bd106fa068660d81a101ca07045de41a18342074c0138f590e260c04053808b16be3b7c61f87e703661f840c14301896206820e9c4cd06022ef40138f59174a074c59e83e517f2062408581a1106e1c4c38d8129025e019c0b981670b6e491c61e8b91241a148448f900b0afa035c79944cd804e3d645d281d3167a0f942668bf887cb039c1f291b4899b0c045de8371034206245d281d3167a009c7ac82c507f2133406e8b5f03120c7c8de8f32899b46d4258c2df24610c065d281d3167a06840138f59236e0b7c1f2923117f1074e5d281d306022fe42588b190216009c41b812906e20df48b88bd0896306240d080fd0086009c435816717223b544288be305822f440eb8c1b05ce42fa180c1a10086042c0138837058a0c04094816710a22e42180c6930d1a3f645e8837d1631074e5d2810b004e20dc5de816f02520dc48b88bd106fa306c21a8bf9058a472c903917f060106860d08bf903a610d62498bbc83a706845fc802707d63d6458a83e5236a074a1f2c68d0d260b7c174908b17a10686013886b07ca2f8c1f58f59086a2d7c0d08b3d011613345de80a705be3f0c2588bd0899b10d45af81a1167a022c01383e517c60fac02784cd1eb200f40b789e317a20a8c40b885d049a07dc61781e70dca07ac5c88fd71749068621a8b5f07ca2f8c1f5804f099a00f434686931fb22f44151856f03962e9404781d7177a05bc0f581a08adf1a4c3468fd917a2009c41b8c1b06fa07340ec8ba5177a133e0858a02886b009c1f5883700a613ac5e884cf177a05bc21a804301223c1c08381e318360df40944435807a0f945f1802710d60fac2758bd10546133402784cf167a10d460d856f05be073c40c456f81ea0b141a844eb80a60b140138f590d1a1a4c023917105023f641b882df167a42e48da8167174a38c45c844cf804e21ac1f28be317a2076459e84b183b6306c21ac2ed217d0fae61d80e901da2cf40ec8bbc87cb133461d83e501de038c5fc831f16bd0f961f2926d07862e440b383bf185e0fac01e8f21108e12c423e8bf887cb49b41df8c2f07862e441f28847105e10d45fc831f16be082406485450a9227e461c4435a4da0efc617868d05562f44779838f08e2306a1f2d26d077e30bc1e18b91073e1c4c38e84b123822fe419c820d03e607fc1558c3f177a2e945e880f32002011c61c8ed9219a30f2013c843004e49b41e183bf073e2e4461791c103e607fc5de81d383862e92013cbe303a62e440b383e5007a013c42184cf102610d40918027167a15bc2758c3a8adf1e2c346869301de03b45fc8bbd058a3f640eb81891d8913ae01391751679133e5c8868f0d22133426784eb188213cc61c84e709d2156c2af85d7187e2d7c105893489d70b243de86ee899f1e2c3c1868f09d630f2013cbe303a62e440b383e5009e00f43c587830d1e133c013818d031230f45de80e510261334275c4f12316) (ReplayFast.packedGroup 6 0xae45a986b307ba22f492685210b290f7612a806b00d221ec4388909052647741ee86dc830b001406f813501262d8424c81b7171e2da4349868d1fb22d4434b804300d6036c389871b0a8a15f40c28055082248340c085b7010e12d415c88b516a623048624411808604d434981b70d1a3f6406f8b510126061402a854516c200145c78b690d2e01ac06d84a90f121e2c5b2841116a60ae4183808716b205ec2bd8b488823001424c8697218a230c43588b723ba12d41b885b70b76105c5a441858a8a037c5b080df1696001424c81b7171e2da434b806b01b61a34347841116ca462c2f084d315c2264c46186b3116e2d4c25a8a55057216ec1e78087030a2d22208c0df1696001434b81b700d2036c346868f06022d4c86286b3119226fc43d8f41213a2d62180c05714aa3d041e741dd80ce01ac0ee4093800a06dc5c780df026a2da4349868d1fb22d4434b80db00b2024c4fc855b0602037c0db8135000a2e3c5b486930d1a3f645a8869709521e24805841103be1752208cb65000a10442dd81df169110463468ac886032d9c02182470f121a345a5860103ea3d041e78b5914aa2d4c1d489db047a068c18043a18abe27e209ac1cd00a6010c0488f07036e1a4c3468fd908ae3c941908411074204d486f8bd712e22f3a208c7890f16278a09ac005026a1a5c0488457036e3c9402980431e0e0c7c3c4878b0d1a1a3c0c183a102aa104486f8093036616345bf8b6f0da22df22c6c0911e4a437c0d9878b0f121044002869703ce014c0218f07020e0c7c346868f0b1a0df40f18c2917be307c368cab50d662bca2c6c06700d21a3409488351076213443791dd04e62e7c5f58013156a066a09ac1b70122115c1908f25026a2e3c5cc8c370742437c4b88c5088af04d4029804301223c1c08381b7171e1a4c3468fd90e2615142b1855f0b1a115c19087ed12e230da22bc693036e1a347ec8b8f0122014c0218f07020e04d42a285630abe163436881ef08ad1b4618f8005173e2e745d390c504aa232443d909488af1a4c0db868d1fb215142b1855f0f160c7c034800509521c4c38e868f06421fb420e80d703661b445e2869717a643145e786b311922a2c43d845705291b4634689f48b1b1e2c3c48411036e0c7c02d800500821c74346868f17d62f5c5d48b97188a314412a858d09321a5c35990c513fe2bcc4618233100610740cb8a948b1b07b41908c32826b04d40f381e903ea42442b18ba883bb1b440a3413f8932134a09ac1b70122014c0218f070f121e2c09f81210642077408381b7063e014c03380db232205142eb8093026a0eb41d48c09058a06147a14135820e2f845f283a521822f6c5f482c5026907760db832103ba014c18f86930d1a3f6403488490b1a279c5f0847317bd279e02180db075a0ea460482c51dc5163643d89e708e62f3c2c68be093cf2f7c2c68bcc86630cc40a246d1908e231c26941b781d606dc36849e383be04820dbc24703c606dc5f949d1a0a2491a4e0c10b03d643c24bcc4ef1e4122662798f20912f216412648698756204a2b7c56f060e2e5240cc10b21e51b962a280c68dbf0b2484146d98e261c74347869305760a7c76a83bf02063d220c1c05503051b4607580e5166515be028804f17c913ae0f592391c9913360768b628963313c8e68c4688df0b2477244358ec645ca1f5c45703650f860b3909687a308943f4434b82ce4aea1a1c87b10610c1e1e1926c800b001410ac68d0d22130c3248610834305f4822411180aa045c1804017a132029a005caa314fa064c4f34005800a2dec00581110bae085461e81a10bfa30e427881c903c207540ef8ba518362ef459e8177002e46dc411826f91ea0032118c78900aa016430142158222002c2f981a08397039487541a585ce0ddc5044111800a2dec088912303432e440028b7b039207545d28bbd0342072a088c00b000a2dec022871b0e3a044402a817b021e47ac11a8f0703be028a088cb91022208545d24111801600145bd80450222069411883d11e0d08560028b7b03aa079c5de81cb82d204340028b7b03c2077c60d8b3d011a005c8db8823103e2114436884d028a06641cf8421090627446058be3234a41245e841a1800a2dec0f481f1174a048c5af4183821e3c1a013c1690499002e61f800516f6002c61e81c903c207540ef8ba518362ef459e81ef02ee009a091c053141d024e347869109d1002e0058c3f000a2dec3c481870b9e188c5348869000a2dec2e781df167a061c31185d703922e9431480450f1607bc07290eb1722043c20b8f7f03c23d0c60d83f518160e540ba82bf233a0bac5fc400b987e30ec0498bbd01da002c5d281231722225c875412381262ef40028b7b0246078460d848708e6060c5fc4123800a2dec087804500aa002c0ef8f7e812700140ea8b7a804f467400bc2df05da0bac5e88fc317f1003630787910c29002e00281c916f5001600280271816048c15882ad17f22e1c5e840058126009c6058171000a2e44084800d167a005c09483eb0015005e0138c0b0d1a1a4c1b8837b06f22f4460d8307050900360028b910212024c61d8027181605c409180e9001604a41bd81a117a1002e084804d1876009c6058171007a1a3c34888351076210479091af09de30e427485d702920e7c1d4897917c500160498c3b004e)) (q (ReplayFast.packedGroup 6 0x1702501c72f257d28063978e8893cf109c4f349ff8e5e474a007c167001d25d607b8974827f13b409f40d58a32035203fc45b00fd168e06f8e4c8a13168c28445b18b62485a0e3c0dd038d27062d389c092571f4449549f98f9a4482433c7391dd5067e279819e8f4b1e9443349f186ae4a8a4f5c79d1ef9279e3ce91968e571cac89847938f2644a23afc793205d15ee3e5875e81431c6c0504129803a0b1c7ab4015a1923d844bd400f821204a2004c523001e208c0548009002a15ea4bcc0ed12f1278e291896e93b71fbc4da47f38fe60e424e3c50d1db5009603a8025088a02ea4e2c7090e1e15da4e0c05900aa186430145838a02160c05f85528ae32524897895086130bdc1848570830709540c145718ae215a439149bf81be20dc42d897a937b17cc7fb49b79ebe00324d8caed13d917e60bf85f921664b224d4c35d2039266e17581d2932f007487346f789e61bda4c9d15922ae496424e85f50dd21cec498814a90d300ec434498f83d2051a4c5c0df138113ae06f84ea89a720bc46380c5002a134a4c1c49909da12d24bfc2c10726451c7fa497b83f209324bac55f01b125c624b84c092df0394923496b89ea13f47484947807a00ec62e45518a021d2c2a847ed803a1e34534921700711ea60bf92c88e6b0f0496446f7807e4152368c36307351b060b6814681ab0b6406a80a28d67160454042838e820c34189825b05051a6600e80871e820b1c3e04631803a040c71b8f410f8118be00e80551ee518060718549019116562fa915b006a13a21d2c3a5238116363cb8efd230515ee020852309ea3efa293c7f9072113361bd8de088e74454136894688af1ffc1c8441d9c0e124c72544118f3a406a206c35500f90fae25783ce86cb1e9c1b243cfa00e3dd4751401d803a1fdc4d44365859a38fa1a5c79b0a4d0a76026834a82bb1e9c71f407f85ae41341b28f19053a3ebc3d4401d80fe00744db407d8d0a3d8a03dc37b1b490076413801d12d5012690a81a8808f08140fe8d6c808b339c1008cbc8087148c08f401d803a0e4432587fb13610076786801c803f36b46708d62803b1d6c3e889371d961fa42248641133625fc024804523b2079c33e801f003a06ec32883eb0086064c0f3865100fa01ec129896f079e241c797904f1f0a10fc20f8ffb12e9010e0c9807d00f6079c129801f009201148ec815d0b6e010c887896e808701140218047000a271c5b58bad170a2e6c5ce8b2b055e13e486a43eb8326012402291d9081a229440683eb0c8e1bdc317859f132d0fae024804523b20f3e31786310b3e14144c1407f879e26dc4c5807f1e1a25fa03fc40500fa01ec413875b07d6094c49b8ecb24d61fa47c286230892107c03f89b112f61bd44c7407f80fa01fc22183f90f850fae3ad87e908923b2c32888271e1a24dc03e807b07d6094c4cd897b12fe3e142ce819306b6107c203d1650c5d0fae413896a879f2bb44c543a18e6a271200bc08b01ba005c0e343018f363b0a146c4af1d4506de24c807321ee232c2db90b509a5061615e86bf0dd9060e83e909f21a1054e10191d0826b105c2e3878e82471cbc34c40d391f60032049cb8f1d6d016e035800501ca037c0db809316822c945c7831f168e2cc41d08b3f09321acc02d8b2902462cac08681e901a604d426b90ed232104d61d08b3f0bae17845a181871429034e04980e500b62ca40358b4101be2c940db831f16622e3c5a383a1167e1acc0918b2b03d2034c002849900a6036c3c5868f164e04442f08b431e822e1c59a8399079e2cbc1bd83a91469048e00283a1167e12640918edf164e2d140fa85e302231b0449a405b81ca024c0db8b41171e2d1c06f8b25063e2cc41d08b3f0d66034c0298e3100b5034e002868d0d1e011c06989bc80b7024c07281b701be2c9418f8b3116822e3c5a383a1167e1acc38e878b0d1e2cac02d8b3908362a2c20383211675034e34b8b2e80b7016c0228183012603940db80df164a0c7c5988b41171e2d1c1d08b3f0d660014346868f1f9a2cbc34b80d30466092c4ff40d396561a343478b3b03da034c4ff405b81ca024c59581b701be2c9418f8b3116822e3c5a383a1167e1acc02980050e261c743c5868d0d1e04447e68b2f0d2e016c4de83211e0e2cec20e81ed151627fc11a81530fda0fac537405b812603940db80df164a0c7c5988b2f04aa00145a08b8f168e1a5c593810b07422cfc359849900b601ac020868d0d1e02241908b3b03da006c40389ff1196214c11a90c509ae066c3298b448223091c0f2409381da024c0db84cd03c6308c19084731861024e34981b70d1a3f6406f8005171e04d45b48b510d2e024c5b0818506022d9422b805714aa0c741cf8b5d051a04441838b4d0f8a2d6420881ed0f762b0450084d102b22b8a146cb5d16ca2d8412380050f121a345a586030bc20a340f98b4913e245a411d445781be04d41808b6501262d8400281b7171e2da4349868d1fb22d4434b868f16a61acc22b87bf1625115e5c787b516d110465b28b690d1a1a3c3e28b590f762c4a180c0df026a024c5b08005036e2e3c5b486930d1a3f645a886970086036c347841116960c045a986b3137e3d041e78b59075229ba208c185000a037c09a809316c212640db8b8f16d21a4c3468fd916a21a5c02180db00aa06047a0808716b2) (ReplayFast.packedGroup 6 0x294c041807501f203cc32581db24a61f7475a87090e161c3c38887410fce028c2f58ee7094e255c141828705ce33cc62c82ed19d5005e0ed83b90f822df45f481c317ca062c29582df002e038c05e87cf0fba3ad4384870b0e1e1c443f387e907a20894529808300ea03e4586864b220a028c35792531dc2175c2f58ee7094e098401c8beb09ea00642a484d9115e20b47f880c7011e31fc2478c7c80332fe400c8e2505da32725fcc48f1cea0bac6524beb97d639842478e8097d7038c277854909b222bc4168ff1018e023c64043b996fa2fa40e1818b017a1f3c0ed87dd0e121c2c38787110fce1fa41e88a5301f2192c05183b897d3076c75a864b09912df60ec87c3017a30bc03a893717d529be6db82ed18f914ae32581db0a562fa43ee42838c96076c2958eb50506287a529cebf14de094a295c0170c8a076c3ee8eb50e121d0451187e70ca228943b18a170ae2288200bcbf9002d069629580a6802f005c60b87e6802f0eec0e18b7d17ca062c3e781db0fba1c24385870f0e221d043f483d124420894129808300ea03e408080f30c96028c92983b91dce17ac3e084a7220a255c77082610072005c6c18d731b1606946c8401794a6370c64f8e27003233e4176801694a7294c2478ca719fe372c00bc1fd002d2f9632581db24a61f742f892b087770eec5f28bf983b63ad25f2c7bf03b606143df87c303120b2453880f318521f743848711066d0eee0ec83bb03b61f7475a87411dc230221ddc7bf0f861f3c6048c3123962fe41df83bb1e6a1fa46058be516192fe661880f300ae2fae3e187bf031230a416481db0fba3ad438787111f6e070c05181d50c962fac5fc4c318f8630be0ed8ebf0fba1c241e84c298f861efc16480ff2432307e3a0835098370f4460bc7092431302e3c78f991fa130263e187bf0592076c3ee8eb50e1244121e8c3d10fcd2fe63ee87410e221c3c3848eb522d60cdc77090b11d8a1e345f7c4a712ad0ee603a80831d623b9c2f585f10772129c4ab83f897d719340ed8eb509912fa63a08a1e97cf20b491f4be58e121ab25f1c19311fa3ab47f78e9c96571eb4319c59f0c65265e0c48101132d1cf6346873d0e451a0e0298b2a864b1a0c19283210fd12f8624c88af1172435c26a42f989de48d213fc2f904b609fa5efc71b0e2615da0dcc549037220cc26a409f8132027c19c412d82e20dec096492d8d4624b49054bdb81fa49525ecc1771eb92f5e35190710f1e169c2504bd381ee014c0c6899697a304249094bcfa22244f22dacb4d1445011e0f5804684bb1a34356914d006609742da4bc983262f166678da903e2353a5dec26d1f523dec80b4bb78b361eb48064bad8caa25221b7c02f06dd0a7e130829e975327544ef89cd239227d25d3c17102ea342a08ac3a902292e661ab8b98974b13ec30b4b9f81ea021a5cecddf19ba35646d283a906751e8e3d189fd15be195c5784b9b8c3e48f2122c6a3225508fe8a48245047e03cc043436f805a0dba5ccc35514b91d563aa8ab2972f015c15e808696ff2dec8df84c116fd2e263f38651169929a61ab8473884e11ca529ca691711245e3cd879f14a51e8e48b87a313e5245e32e928c8823104448b8ea2972b0bb45c8c69714451ace54686b314f52e365c687690eca376a5c6cdc30ec637225c4ce2f05d232aa173c2e719da0ba462d4b878eca39ba5c2c59f080d2dfe12e86ac95671b8c95b465f9566197a5bec5cd09912dee01a803706dd2dd66aa81f119b12dbe04286228aab0cac2aa872296d70d841404b6987de1f02204c357084210225b3c08107f11b36366869a96cb31b40f88c5896c71bb43e04b6185860b241cc4b5f89ee12d25aecb5d0c963dc25aec7f10c962d7203ec35700f92d763fb8b0896b30ba48db44a1894213125a9c53509812d4606e91b48dff05b430a8f550d811bee37f86fb25252d3e346878e969b15c47e58fbc96970d741ca4331807a05bc075880a84870a94121882d0186004400983309693061c2e88622968b17cc10f9122844b08947994b43821a177c4c740c98a9a03225a0c0dd2472071a59fc6e30f812cf62af889a8eff1dfc205474d887a193a383c74d0e0d2cee342837d06ea475c34e40bb812a02ea598c7cb257123be01d80410a0a1ca44778b30966b044c8c74b318b3a48ba597c3831f1e0bca39ac3a920bd1b660bf821d0e69007600e86d8965700747a146e1803a1b82127c01d049d11ae00e846a86d300741b4451b803a146a594c01d24ad2c9e00e901085bb007416e44e1803a1382428c01d10a12c9600e8f3892af00744ab4b19803a3d020d6c01d03592c5600e8e36836b00740da4b13803a416a580c01d20d52bce00e8fac95c700747d84ae1803a3dfa564c01d1f2d2b0600e8f56925f00744974abb803a3c4255ac01d1e112a8e00e8f14952b00747834a7d803a3b52539c01d1db129c600e8ece8073007401c4087803a021a537c18b0f850b9e17582e718ad29a617582e7192906de27681b694ab0074815883c94730074798427b8a6a480c13d84c892f301444bc43fd8f960ff2013c0e5004d24e61af8b00863700fc18d46bd8e5e1af23cbc79712710b8e37c82e28f331e647f446f780a21bda2a8c5810aa128d63ea8f688aff109c78544358afe10d250ac7f51d65283e07991fe86cf1a4c1b345c18f36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9de065822107ee0fbc325827719020e6421f85ad0b4e057c41387fd092612244fd8a6b1ac22b721ccc64b06731ff41a28a2884d703f413542778196004c11087bd07ee0fbc3249003042a32043e88c0b06c609dc8f882d90bfe180c33b815a85b3127481686e309cd09de00980cb0442320419f80958f7a400c10a813b0c921f446058385244620f432083f70c96209c3ad8ecb0cfa02540f2830d067224a204ac21522ea025416780b51ece1b7a04ac33920fe025424e849f0aed088600980cb1f2608845ae80cb002609dc1c781e3039e3f3c56685a90b4e1e3414d88271546035433e427796ba1d4c2d485a70b5a1e343c2813b07361b146288fcf159a209c16c867d16261a8440842218026032c1648221031209dc61f42218026032c164864b027608840c684bd04ef0d7420042218026032c164813b2006085437888110eae1a7c61f8787070a0bac110928a834b1d6c197833704ee42ba065c0cb0b860e62065c1a503b6032a1a4d29b12ad032e0d280130732192c19f813b0b6e2d840658fa308e21bac3c58b9b19023b2c32086490b9a078c0e7867d01aa266c30d87690692014c7d5856d17dd266e2cc855b0aae01d45f74349868a0d2464a461b81a20412238c7d118cd032e5b081a500260e647ee864b187e0d741c586410c9217340f181cf08e24a9c06580830b32313a065c6f30de21ab4631870f0e22137c06a80a30cfa032c30d899a89bf0d841b18957094e137c270867c987f004c325813b09792d8632583268dd72d848838b4f0dd912f65b086f11d9211c2193c82718cd02ee1939104812b02ec04a807512ad0bae3758757187d08863c386f30de212f43ab8c63012a255a0d2cc5b1f46447c809835d0732187c0af813b0b6e32044138c870442076452980f301b61da42478e77194e0bac0d24c95891e069669f8ca719fe06946c54c87867e315a640c64b18cf1fdc7b84c638eae492262dc13b073a004c324864105860e6437986a10de2404c3c587871fba1d5c6208fcf104e48844948c5b03ca062c35d825301e61da42448dcf1a86340c6c881fd1851316e19f81d918af12246ff4c418c9611c21ccc7c3002619047ee813b18821e341cc901316c22d740f181cf0b4e209c49b875b254e19f406a86f118a32b343628aa2988304ec009864b0c92400c834839d03c6076c0e7847107321d6c62080d50b22313e3b4848f0926380a620cc3f0dd71bc43758079097a255a61fd24912ae127425e8fc10d910ce634f874484ef1a8413b809d00710cbe3ad87d100ae096477080390dc61a8416c832f1d7a119c19c4c3782de25ca04ec2d9013a0cda058c0b112ad266e3788acd010d1fce29a920a80270cfc09d85b700261fcc6208b8d187e1d941b883cd1822039c085812f107620948da899b05d230dc1c787691d0d30fe0ec8c3e988b400c621c2150f1d31060e18c3f8fe6124c70d4c3d99ae30ee0f88d529873376c6a4925b1d2d2d666398d7316b2354a61bc7691c652be609b82152221283602b8a0c8fe71fcc0ed8af898670ba405746af8b3e1aba617c9371fed2d4607b8c3295f330cc07b87f303c6004c1c783710b6e2be424981cf0eca36d46f38c9119d2042c1748c2f16a12be609d8af9186603dc06d813b0fe6078c609854500260e3c0e787651a3a319c6968cb916b207ac84c907697230ba45c84c338c921662618c0e101ce3152609c6490b212fde0b78eef02611fce32486bb0fe52be63b28d268fe71d943f941a581160692506c957007209641cd497382e6059c6b5489982d205dc68842d585aa02cc551426ba44a09aa3f9c4890926382a361c0511131107608b815e80271d9419f8013091e107210bc0fd0b31004e009848f03b604ec6a080570b6e404c1ce8e7906ba283475e821703b21b0c6c68ca905d6039c0d28089011602344ab8d011b9a137c2de43cd8ed232c210bc17d00ae447c1ce815b056e09440434013879a123c71d85b7027635042d0883510520dc419f8bf7002639fc10b87691d06088608082530c923faa10bc217044237348748d0080270eb4009905f1cf207fc0e08dcc8027168441a8875075a417c14781ff002637340df8ca905d6039c0d244718fe62be21e6c13b08e2344c4b9813b08e2344c5c18b8106ba30c41e64c118ed235224b9c17d02762e0c5c0833f12e630446a3821d02c2304c0ad4c1188920cca238c3710b6e123c2388c1092e705f4079897298270d8c80e4c119822304c73f8d8d02fa08749648c31843a26a45e74471868a11c41a48e7903ae07046548dcd236a042c617c823107204ba614c6270c52175c2db893520ba168260dc5210b6e49620a7c4f5029d305e385871b0a8530261c6878e97f30bf48fe46d9843a1b643ea87d108d92fde5fb8bf905660a9471d4bf997ee38d41548e4a97ef0a9c15a82b11c712fae86d898297d314dc7f54be58bc2430487684d883bb12640ee4b7d806e4532357c505207514ae3b28d5687771d9466d43b99aa236b40f88cd285db0bb410181ed03fe32f2176c01f03d607a46604047808a011c0f481ef198d0b9e2488c62808b0b9c023804485cf332c6a5820b1b650a0e24884931a5d031e6438c5d18d6322c642816707520a9c1bd8e84817b342c6ac8d5f17ee356a00ccd21091e347a00bc64d0776306c0e18be917ca062c00b87cf1e66) (ReplayFast.packedGroup 6 0x168e7af8ba48a4f02f4275c7c308ad137e04c822d03750bfe29389fa85070bfc925424f82e205bc0b38d5e817b093c22b87bd0c96093c05e86490b3203dc06d85910a8a3ca409d85c30d763fac8ba80130b6e18645b4828303ca107463387d10806253c2ff855b097a137c68f8d0d03e232da26fc37109be20d441d88291fe22d5466f8cfd19ee488c0b786f719d5137e2d0813102de357225ecb6519110a0e325824f017a19242cc80f700ea164409d85c322ea073c1c28c670806168a127c4570c9202f42cc85910b6e0dc409d80130c9617342e186bb1e52036c07b84bd161e3f747f591750c82186414181cf2026447c1ce903f0f0e057c12784cf1626347c6868cb718ce07c420185fe899f164441d882518ce100c3ac892903761a8404489d90e890a0e1418c6686c326fc26742838b32164458787d1129e1e3c06a899a849f322464b8483193102f61b089810506192c1b080bd038607640ed818b0b861904009813b06e216dc2008795171a042c046812f106a20a40658c670b52036c07989c108ae18641fa8b6920c6093c95386e50cf90d8605e81c303b2076c0c585cd0b861904325801302760dc42db8fdd2026447c1ce87870f160d8414184bd0586032c22b8c67049e021c30c85ff179e2044079867d0a8a035455d895709be125c586869509d62c4c6868d1703fa32da275c835105213ac64f8ff119f113ae41d88bb0972326c3138cf4897313d425a400982d60022141c64b017a062c1938f32817b17342e1801302760dc42db80bd087e3f8c14190cf09721aac18684eb070e2ff45ff878e8d57173405e8fe30506433c325818d016a16a606586d1010d12e605e82830c96032c1a78b188507173405e8fe3087e0b7c320864b002604ec1b885b71fba404c88f839d0f0e1e2c1ae8279097a1bcc30c8fa702be12e42d486ab05062c4c41d882514aa1b148e18e4f090a3912362c491192d1aae6fb8df31a3e32248e190510d8916a605a85a889730bfc17e886f03c90a060298b9e817b0a044c08281017a17342e18649002604ec1b885b709721e542758bfd17fe39c473192230f1e1aac7138385172a394a275c401093e05bc098883b104a13ac0e7876309163962275c795171a278c3b18e668973073483f8b8d093e10044c589c0850302f4009813b05020a0c68f4281817a004c2e684bd0c9613ac7ee85c30c8204ec1b885b7097205bc098883b104a1bac0f29013073a1e1c3c583610586227414046eb839e1bac52ac4911c8d1bae2488db9192e278c72244b98eae0dc42db8df71be637b45da8c8909ea148c0b8800902621bac156883b06c2378445d913b0d2a12e2275c649002604ec2db81e3039a41fc52a8d1f1a5e345c65b817509d5295652a849119e2262c6dc4a559bda12146f749f980ae021a4bbce7109f2398a05ec977017a26063de8456817b25dc62792c1027602f40f2835100ea192c23885cd0b861924320813b14aa26041cd8fc30f1d26063c583870d561d144374977989e4b0409d80bd03ca19043258fdd20260e743c3878b06c20a0425e889d8d4221be633870d904e1d6c49446c58b4204c45d38d5e8c4f20d441d8829104a27e47f840bd989e0d4403a914f25823a642e686410c9604ec0e780bd070a0e3c36290430f7a433c31386ad0e1a4512362c64b070a073c2e1813b18ce209c2d1c45718ce18645b487d11fee2b8a05ec35101b601d48a792c11d3217342e184bd130202f42d1845718ce18643e88827173617fc36281eb03d232ca362cd0b03fa32d22d1cd190922345205ec3710b6e02f40b78bf70262079c41a883b105221d441288bb08ae319c3d886190fa23b2c3ad8b9b0fd249d43c7867d063a0d8c1b0854501aa2aec4ab84df092e257c34a86c503d2168c6298cc313c63312362c6c51fe232ec66a8cd1199a042425a83a922011b1663d8c6918fe31e412a8976817b0dc42db845718ce18643e891271d96209c3ad87e924ea1e3c964867d0bfe0c741b18361113a151406a8abb12ae137c24b895f0d2a1b144168c51021604bc41d886f117602f425b84b503fa161c6724c5199963fc463b43b985da0ee40fb81f31975313e16386d0987f352c6d387351b552fd67698bf4981703740748cf897df1d8c6c44bc98b4204c40b98d8496c307f46c14b138b4204c40b88d7893f3160408f49c199f21d8c67e4811a24e4a9a3cacca30ec6327a3abc75701ca03b464f4757991203a46fb473395763aba16cc2d919be037464446f19c8e11dc72e46d188ae0fd43e046c5907221b42d080bc8d8739c43618e688bff1ff44fd45ad82ea05a468745a98196021a25ec7c108ad127e6fb87631bf9100669e87631a6d0e663df8456869334ec65b854f1a690b6607280df18b109de290811e84eb1ff454889fb17922bba110c7ad13f108563ca873281971ff44da4013867e032c13b8013087e0764186838704ea070c0ec82cf06261c24385870d0e1e3d9c3c78aa316ba028c5079250802709dc0ed80cb002608843de82c9067e04ec10a85d5026e1e143c687890b562d741cd88270eb61fa45298a0f00ea069210ac277038607640ed86490196004c11087bd0c820fbc164864b027608542e490a9125a1aec1cd86d10f0e0d244e0824f0f52180c24e82d901aa255a1a4c36118ce209c7658a530cfa01d406a8abb0691)) (q (ReplayFast.packedGroup 6 0x48dc13f852e8c2334dc01e86c2848705ac12143619b8634dc67c83611cdd14f6308853c9303077c60b4787a26e1bc63c386f08a27144c0514977972e0cb4082407b80f636aa1cec39716d60e72261c78b0f12130a4b9cd6f1c3a08046da496b821e49ba1bec70d06fa0de4710492d80ee188a44ec9e50b0227a2121c3a9048519c631d867121fe079244cc18b248521be028804d1acd20660c0841c818f060c07380c68677315463b833b18d5120e24181f503d2371a408c3031f0d0ffe0c683fe88cf060423347a9858e0a02176d17d17bd099613282ec862b1c2c38e831488cf1f4491e424f88ce093a3c6cb591ad10bde17b8fe68f0f123423d8e7a8f0b1e1423a848d1c1d1e1672f84771bf51d5e12d82848e8b1d14503843114791d16217842d14311c367118e4106f634c2185cdc316c233e2010c30b00411b963879244840b374474682051a0910a64e58429139d0a0e1418d371cd21b946e146f7a30a39ca368c6f70da2350c1bd8e2e8dd71bac69241839b52347c6f68de1030637a2266cd1f099a37b237bc6d106f20ddc69546f39a6e391c1bd8e268dd7380c1bd8de4890f121c69246e580a21b660b788188da338ac69f837d1ced1b16028804f009633ba355d1b3057e0bec7e3878e8c4f00f4020803b18c90bae8ae90bd05d502be05786268d3f13bc27a8d96849f093c685816b1a410a7614e81ed03d235f214ecdbd03e6353a057c0eb0ead00260578d231a16317469084f5001102be127812b1076209414e84f50b0e02bc646429d853a43cc0278d5a8c4f1d5c07780e7191d185e01e803f0076317a2eac031240916b62d681e903de368a2d6cd5703ea37722d4cdb11c3208046b445a3995a44b45114527800a0c345998bf318062e545e344e78be21b221dcc4ef12d5007e1dc801e899f0ca427344c382422a52194c6911f010c5e076804d02d20c5c19444bd868a2732104c20903d207bc6cf44879bd6380c6d881831bc912060fc8cba84cb099473b84871c8d0bb66fb8e0309023822104cdd903ea354a078c04d01e1007e00f82ed199608246a544839a9e07bc6c3447183d207cc0fa8dd288cf05bc2d643f7821643c21fac18d245902d605a8086804f07d40134283850625da1ccc3991cce13b4736439989f213cc730436381b616643ab42eb8d261e3a141c4f509fa399a132c483091a394a0ddc36f0375063e23383d281e301440278d768163015c15c8086812b415c64240138c96319c05e80950026115c3e890271f3e2be40ad815f046649da009c64b18ce025405e8b510026115c07987c314a6283c11187ea8027192c633845704ca004c0588757017a04ec1b885b70f6203c469b8df717ee122c0c781cf1ca503c605e87b104ca004c05885b706e204ec27587d101e20bac5e4883f11f60a0c6fc84fb06c503c613280130eae02f409d83710b6e073c1c2818f188a03c42e48bc91cca20fc47d8bf706c737e44b986168163025405e80b108ad063e13c832f179220fc47d8c37031d0cbe68f8d1703d2343213ccdf71b8607a46c1418f831e2e946fc81e91b09069664481e918d9063e5d28dc481e334e469b84c31a3d02c6029864903c603c483f80b1026f0fdc1fa8086816304ec809839d031e1e3413c9083200502563258c67016202540e181d9017a115c3e8817d00aa409c3e18af915c2056c0af86d924ed02c604a86490d76192c6338265017a004c09d83710b6e115c3d880b1196e33ec67c8bc902e620fc47d8ba481630d8c04a81c304ca02f4009813b06e216dc0588bc9065e345a058c64b0026099404a81c306c6115c05e87bf03ce13ac75f8b0f07ea032c0ec827518161f440ed8649027620d441d8829104a02c408f82df0732175409b878d0b5606941cd439985be24b41cc81fd1fe216046c1439994de36ea1b1c64b104e17fa197c1fd1a190b566bf85231b0509d662c8c6d03fa31f2058d1b5014e022c6674095812a192405885911fd602f43258c6708ae47c4813840302c102563258c6708ae02f409d82650162149c04a85d50f1a09d41cd82d503ca19242c884030f1204dc3e8801305b2190432583710b6e1efc2ff84bd1e1a133c5e482eb9a3e122c69842758162192413286410c96004c21b81cf0b22100c13a40958c9216448f885c90b32313489391df012a1efa16ad175016302f4132864b0196115c27583f507ee02c4082808685072f240b7883f091623ec5d28e54816302f409d80b10baa09943c484570f7e2d742d5878d026e078c1cd8283141a02cc19742838276099405e80b10baa1e2432580cb0f1a078c1cd8457026e13ac1fa87bf16ba16ac3c282d5034902c63258c6708ae192c05e82650b9212a400284eb224e1f441fa83f70f1e1efc14180b1104e02543d486028507041431340b180b229c424e80b084cb149c1329087104e2d72132c39906c60bac29382c5017a1924320864b027611c42d185d50f12169c5ae8f0d104e24dc953851d0cfa0c7418c8265071e0a0c38681e484cb04ec1cd8265087e073c1a880d500ea2a8a2d1c5c91885130e44c85a2873302f41cc436385d6149c05e86490c82192c09d878d070a400c0f2839906be0d8c3c5878718ce209c38681bb0d3e00c426142eb8a4e0b1405e864b027603ec96085a901661e34801839905d60fdc313c0cb210516a60f18ed70735) (ReplayFast.packedGroup 6 0x45dc3704225838600220ddc0bd0375070633e85d5125213a44e240a18142073400440a183823ac4112867103823ac45b78ff30fca209c00487d10cfa3c340504225801218ec11242f58f8248cc1c242259fe6002420981c11d622dbc3f288270fa219f4050c7c10142063453885770642137c21a8ef08383002431d8ff3104e0704004867d0b8608941768321086908963e88ef10f1e105430f87e50cfa137c05085d50aee052c18e8566838300247f981c11d6222620e0c009043207040c58225086a1f943e880bd0f82226492780830ece3e742d5863d08ba0efc0a589bf0cf909d626687690dd5002600482750a720c1475882750b2e100c311818724a607943e8892d0ac6483416780090a1a19345b782f5221e17fc19c830886ef13341bb437d93ae272421589d284eb0024182864d0eb61fa441389371fee3ac487f8b6f0c8619f41be9267031a29c44e3832104e90df64138009060a3ac487f86430cfa1884326875b0fd224dc7fb8f0d16de0df44f185190ada0cb4252873b220a09d21bec7d114b60d4488785110cf90dde6ae8ded1bd21cd468f430d86fa34bc1bb8d28860b192400442cf8f161e245714183887241e2068c0eb186100863a183128013008400486208167034405981eb187502ce66b81e9198902461538e3c801300840048b6f1d6202441a89039104e00845b78eb1012224dc7fb8351059e1d6c87f892d00121f4488e80b2829f33a46da81fd1add02ce0f2864f01660c1431c814e812300847588599104e43fc00481831d6a19143ee90390cfa1c2438880910c46061c0f2907f030a27120c1c021223a060a13ac4870bfd060e0048021104e193c3378eb10b3243fc5b786712122276428c40919ea2188a010c4570b9e002413a81e522ea187c32080bd0c961f44413867d0a3a1d6406585ff0d3e0c342b48091065a41fc49b82df1fee1ff4261848700421ef41328769149e1c342458182861b0bb423380f08617124c17d42758b861aec0ec861f0c82173405e80090c9616dc3e8882721fe19f49278f330bfe020c17684670f1e09d418584890d4109d63b482750f2a148c434874505be0c347968695217921a66798dbb03fa35ea3caccf51b7e07f46bf47678f8248cc7ce473d891612146f646e580f21a62350cd911a0607f46e743038ed20c0a34fc0fb0d31121e24f8b8d03d2121c31bc76917dd121e24f82790eca121a28cc0f10bfd0f363ca87650799111e3b28da088033cd419686c8877310043b28c108013115c0f08008864b0bdc7e34303834a05a40ba8d78830b061419b402581f6009434c40f186121b9407842fb893e37dc3de848f1c0503c61dc8447187900260048b6f1d6203c493d82fb06a2111432742fb80123ac42cc882701e249ec28e8b6f13c6193c3a681db0fb611144ec84a5064a24dc93d928f16de3ac42cc89e30a3a11243ac87d11f3a1b2c18182fb175112963e88569126e2fd2192c82700122dbc758859901e249ec32789d9088a1f6c94781db0e9a278c28e84490eb21f4437289371f3a1b2c5d4830395660c0c2bb872324b21294131914c860714548dd825c81e300247588b6f125a209c33e863901e20c940f182f58fa20d4418182f5126e1d6c0518ff7029f130c39140f18012209c0ed867d0c7216447588b6f0fa2278c0f1864501e2053c06c89370eb600c404d8ff70fd213943918767065a124c28c4487890e2e3228cc49f0f7a441435081d6829f2dbc4f187d124421d9c28c85fe81e3209c44e800903b616440f1867d16de278c31c86371d621f4461786e501b224dc3ad803101361fa427284c10e460cb40788a0d0f7a441412786a1029e1da40d2c73d01e202bc0f481a50d3e35d46bc82d5054e21a20a7c24f0c4e1da46f08c891b5237b46f982ad029d28364f183858f1e1f041c28f9c93c71a3c34686ed086927668f2818124510bee06882fb1879273e49b8f9c8ecf09e42ff46e58ed20c2217dc44705f51b0e153814e8a330ee422387691879111e0f581e90ed233121dcc76901a101ee03d8c3e86132f1417dc2fb03d607a465f42fb99be07f46ae4009817a002432582839e1a111a110c0f50d31075e3618c8e81a335a467281fd1b610026413861f0fa202f428c927b0eb2147400483031e52170c2e682fb05da296c02980f516310026413851924f6147422280bd05be187c2db87d103ae17340f1822100a6158c2b680af0dca119c184893701a20cb404380f1054200248b5849f171a0ee414185ff0eca121e0f48da087730ee436c84010ece3042004c0af0012121c2ff89cb892609e2004c7690bfe0cbc0c180090e7b12446dc46e58e161c7421a918706210026078824f0216002487981e90d3d08860f188270a32075c93d851d08921d64222843b017a187c20f87d1059e24dc19b85670aae1cf42ff87fd1522293c5358aef15f62b74342879d0441159e082897714fa1f020ebc0bd0c3e075c87f8083020203cc3ac82cf126e0cdc7ce83f91da23b6c3728ef3167e3af228cc8270c8219f217dc2f505f61c8c7f085150a32159c4e78f3f069a0c744e549cf8f1e48cc1e283690f8201e488249cba20a1f0221ad173086a1d945fe49c188fe1244721449f9c36127a1c5c38b1f8d26fe05085768a2f145c0508578933738346b481ff1b611b0e243852f85d2379213fc73b0d52))) (q (q (ReplayFast.packedGroup 6 0x1d5a0cdc2a1128e0eec07387651a4e3854709813f036e230c0b88f591c0e1bac1608de6813702f42fa85f30bde066c04d81d38b32164404180f70afa1f0485983848137066c8ba80bd0be6078429085370a62026c0f3849303a619c433787c0849305bc0ba8d2e83a717d41cc861d0d060a8426685450be617d40e985d70492092c02886271d76204c0db8f590152326a0e9c1e717f639ac0fc81fb19ee0c1472d409b8a42066c8ba80bd0bea17cc0f08493029a026c65180e504c61bdc8498cfc8137078405e85f30bea066c8ba85210926053429883990a6e14a42eb809b01a2074c0b78c611a660d2465b8be117cd074e0e98ca118b2153c269890d0671074e126885910b623047ac88b7023e074c67a409b8bea0e6431385f30c3a175c26686830a8a0a841a0830d02de2dcc04d4341993632845f0890b06731fdc333430d80a24b0a0a6cc9d1a6a05bc0a681cf1b81098e29885290a6e14848ba85f30c3a1334341854505420c340b78b8301371564745809b2222098c3f6430d8c4e06dc1868cae836f01440db430d829a073c6ea4305899a15942aa41d38932435c26b419b8336072e0e784868337078405e85f30bea18642eb81e308720ee40b78609079a02bc126885910be23040e585210336074c7388e6d0a4609f44b8830483a71d8c3088e6900e21b5426b849709321304731419b877205bc057824d10b63d6442c884d10be1d943b087691d2a073c0288c4b0e5202bc1e683b902de00f45c68c3905f2023408581d303361e7c1a082e10b3a2cc479088e709da16fa0e5c14d039e2e320a7c169049a216449f8841126a318205ec1cf03c2175c05e849f03960c340a7876506121e140dd414f86721e140a7430d893e45d41868c891b52347c49a8843108e3d6441788c70906036c06883630b2e14c42a2855f1be604fc6fa4483a48e14842cc859101ee15149008cde861b0c343b28db4861b0eec073830c87771d94648430d8eca324469389351086211c7ac882f248e14842cc81c701ee33a20e5cd6f0eca357205ec0bd0396079c241830d03d207d40f883bb099a03dc3c285650b3211c45d585370aa90c36241830d03d61d9425e448386121e1424144bd86721e1466441cb817a45d42eb81cb01b6039407580d10b2e166425e8c7d0a8a157c298810d193a077464d41cb83c202f48ba85d7039618dc290892c8c6f226431b8169049a24fe42c885b10823d648538146925b16642c880f70cea08f205ec0bd03c602ba05ec0bd0bae43ac5c641cb8bae072c44c4637861a18dc0a64899897a124c8758c7c897b31b43b28c748397175c25e81690926072c68b8f5b126912f630c830d0c6e053429085990b2203dc2a28ea50c9e111425e8d0d0d8632fa31bc16f1a1a1d9468940bd8c6e02f2434cc8f0feb24d47a792468fdf216442d88411eb21e544b78d53126a346a3cacc8318e61b4608686d08a37360c1f08d36836306c428d47858ac613323b3cb0723e21442297cc8f0a5e37da104c1bb0ed20822243c49f171a121c0f785f308711d6626690e50a2616423a2c7d10e7b0604399473583da3a32399d1112236056a386c0df12f5005607680148d8705bc36146eb81ce30ca023c191008d032607180c88dc305dc5a146d182d2263a233c2a321390bb6176846687eb1ef41fa45b185463bb228ac5150b6110de3978dae82db10dc593400382da000a019c03316511b0e072893e8d431c84592469f957e1604556467d85d2282a33ccde305d2322a338cbb516ae07e4600466f8c3a3a2c1de92c88c7b1fdc4fe46398cd6319a1dfc7f7077d187e7658c6688d711b406a846a8bab17cc3f38c668b5b47c4633457d8e2a1c7c2be426184c21e3a2d5c23d0cee319a2b4c6750aea17d411e4567847617cc120452b8c32115a288c3910fea296226fc7f71559133607b8596894b15d47c184678e361c4c2bc445d81d22742223c9db137510e677f8b871d2d10564fd87ef13f9104e27e86dc87ef1e147248e7d08f6381203dc07b1a290d3668f810b1b510cde1a7834d010d09863ae8e510e66098419b43bf95fa28ac5368b051c3e2942132cc5704c90e7670e8ce90a9e385219cc5ad12e50c362958d4e860b399c3b48e9285f32e34057849f07ee0ee216cc54705f1034606882d8850f3f4419484c084cb1cf46ff42258ed2347a0e0c7691bd237b464486c31be506ee24191fa80130024765411d83e23642050c9371e7d002600481c9014102f62238d828143115c05080bd0c4606340dd8eb10b2e1d6433784031e1a2fa408e41bba2ce1f0208ec0090fa224a205ec0090c76002405080bd03761f447868937023a170c324878f161e16620ddc1bb014102f605086490b32020c05e89ce837719e460940a1801218ec0504185926e2dea050c0a100121f44112862322ce3bc4413867d0a3a1d640dd8f0d038224a426f87110e86271474c818483770284004822524a63ac45b787bd039e193c8f787dd2072307c1ce82871e1a06ec13287691bfe0c342118a36837706ec3688a08837737fc3b4830d1411047608e81ba844b1f4400480a11fe6089418287bd0c760ce419084df22de3bc219cc7d1001202844138ff3060a18ec2e1867d0c9602f40c8865105da1e3c1a984490ffa293c5488aef15ba10845c241c18d1a1b8c77884df03810c1620a85c30f1e) (ReplayFast.packedGroup 6 0x18a2078c0591d5d034618c83230e4503368e78e98818f187431840bd803216b48b140198032031c21a917503c202f406681cf0f121e2c090864d0e361c742cc8fd50147028c87140cd8032031c21a80bd0e261c6c2f9900b0c9a446205ec019018e10d40f080bd039e1c740658c67098647c43ac40c78032076c8c040bd80321c4c2ea401983b60062057c7f70d3d026e277811080f713bc0dc404787221e4454e401988ae078c00c4031811e005200cc1cf0062006404d87bd015e011c03d82331faa02f43b48786817b37b423c8df080f700640f08047015e00c40aa85f50be617bc02a809b0f7a187430c80bd0b2204145cb80870d8a1ba416184c900f61da40eb407b928e36a46f68d1f1bee05c40e04047892602bc03d8fd500620064119801903c2026c3de824906c600c493b815902aa17d42f7805503ce187430c8c67049a1f3c21e844310be1e3c02382870c2e1bc406389790542033404340c7829a39842918c9c80f7026c3de803103ce00642f981e1015e01542f785f502aa02f42c8861d020a2e5c362808705420b0c249861701a2092403d824d10ba205c2c28587153501ee124807a817b15f413040af806219341934095893213b426b407b8de60d82023d275244d00660e7803103ce026c3de86190bae07840f1824f003224b4023807b033637dc6ae8c891a3e148c1f08df3210209d203dc5d70f7a093c02380af0c32093442c885b108220dc0cd80951a9e34346bc807b21a242046b84095926a051c0868d1680f70b5463640198f7a078412781e303ce18743d885d70a42193402385310b56093c02384cd01ee1a0c2af8545172e0a8416180bd00f60ddc00c8347018d0066313824f01e2006449a83e110860eac04a40f19ace06dc6b240bd817a039407582e718fa326c64e8c6d0216077205ec627049a216c7ac80f1017a35fc0db8d8081e321644208935127e0b9a05ec0bd18de06dc63840bd92de1bac6a64047815e011c126885b1eb21fbc3b4814f1a9e25bc6364047815e011c6b48db110d23492023c769044a35746d487f5191100c60e7809b008e02f42fa85f30bde015401887bd0c3a186405d864f0f9e444439992c91df20d9c078859901ee0cca078c63d01e219941fb413f8cca376208ac1ef0e6903c655d91f2817701543e9892103624b22023c03101361ef430c81e103c6093c02385990b22020c06d80f70a8a47c4752864f0e9a1f3c22284430c7a007c184804508da155c2b08ee7073e0f141928493067602ec3fb8a2a81770ba45ce8678808f078c018809b0c3a186405d804701e2069402985f1010e04543e787db0c8a10f422284431dce186c34081d3126e2dfa08ac047034a00c430c8114808f02ec0f180af01361ef40f0824f006218642eb80470f9e11144e6863d23e222747658ee7071614bc126885910b621047ac8795027e1bcc28d413f8f1a0ba449a8d2a8177078c018809b0f7a1864365807901060a8437386e905860af426480bb01e206942f585f11f56129c08a87cf0c8a10f422284431dce04fc06c8681031e0dba09fc1a50be217ac8f8846b07a60efa08ac6390c9d02ee0f08619022a011c21e8445088611fc5d440478c9e462420a40318c9a06ec018861d008e1a0c09f809b0dda190c32681cf0a5214dc0e585ff003e01142f886810fa21d4c05d4047806219342d690d8808b011c0228b7503ea120208ac7b104ea066c6ae834d1bda04546f4419b8ed20c2a018c13f0136190c01886ed041217cc2fa80bd033617d430e8e9b2591082609f809b00621bb4321864d039e078c30e820901e2069402985f1010e074c30d868083a7074c376420983c625b420a80871f9e1d4c08285f10801074e3a98400806319340dd864d039e146404d82bd058619340e781e303c214843de85ff006209d40e98769044a35746448da908ba003a0e9c1d704f100c60e7809b0c9a020c2ff81a50be20af40f1813f0f7a186463391f101b200c426283031395069610481a4827f193409f81bb817a319a0cdc71f0e2a15cc9418c490ed2300209fc6430c9a073c39d809b0dd218740cd85290a621a0c35681bb003e072c30f85eb0d021f943e8813f1d8d072e8f8858f088e021a0ddc64d0bfd066e0e781e301361ba430e819b020a03c44b680868337078c05781e101361ef4127864d039e14842eb85ff0336251c0d285f110de06ec13c832f069a35746d48c891bda37d492384ef104620e44228817001e0f6c0a441bb8ed20bea0d2c1bb0ed216a20cdc19b01361ef439d81e103c6193430e85ff049e190c0e782090be21a043e88493053a09e419587e50e4614b44bb81a48337026c0f1861d0dd2014c30d8086827f49d419240bd8be6066a04dc0bd039616448f8813f013631020e5c649027d066e3a287ea827f02f404d8766817b02f42e7813f03b6078c0f385b7039e0be209fc0bd0136073c0ed864b027d02f604d80bd03c607840f381cf03b60e443c882f8817b076c04d80bc827f121c17f40bd839626c204dc1db0c3a175c05e85ef0be617d404d849f03a6078424f91750a4214dc29485310d4e38440cd813f191237f46fd8df51be6337c2a78be11046047a09fc3bb0eca38547098ce9073a04fc457882d1fe1066e24f84cd0d0615942a2819b176a37f46fa8df30ab2126409f88c3116e49346f0927505ee)) (q (ReplayFast.packedGroup 6 0x2ec855410580b61c2c191818d1e7e00743ee89370335016e00e8fdf00b6041429c83230f7a007438e870b06260c64182868d0926149a082c01d0f1604140d683950d1a1a3c18487c0835b041402d820306461ef40d680b9063106b600e800509521e2c4c0839a820b00747ef871d0e1600748b8830f0fba4a1418340bb8c9e007408280bb03c902d6002868d1482292451d405b8e3a1c2c00e805b016a1f048d2830f0d1a077c0d6405b816a1f0402d870b003a1c74346821706260c640d6c52709120c92082c6930d22193c0d681e4816b0414191405ba30210d43e0870b003a1c743c5805b06260c64012c39b0049016e1919181086a02d430c805a816b0c8c8c087c1031a10d410a82c1063226b405a421584d20c8c8c084350e1600743ee871d0f161a34187839b20fe0bb43208aa715ee2b645848aeb250a085455c4269a30210d402d412196de0d4202dc05b159500760f0801c81e31a3434786ed161e16643248b6e80b7001434680f0803b016c00e8a5a80b700748b74025800a12a43468aa7208e2f5200ec1cf06461ef4175818d0d1e1a44012801d015e42ac27485b70ade04840f186491e522fb400284a90e3a1a34385805b0622168c1818fd515c2041c959849316e1009619187bd05d60014254871b0e161a3c34880af09d2078c780826900ae0014254871b0e163c04186801900490c3600284a90d1a1a3c5538aff15ee2f545df86970a462d1a134c56f06461ef4385800509521c74346830d062210d42d1871d0e160c4400284a9235e1a345128aa715ee2e845ea84af0d2e09a436c8b8086470c8c3e14305862a0014346830485d7001425487890f061a34160838f05d50c96002868d16722f345c88c2c8647472c3df405b80b62ecc0738b2c86330014254870b0d260b0477b430d80b62f040778bb2860f3e2c5dd40578f06015c18f8307059d0c2e1e8819a86130b0c3764305975e2eec5968b9517850c0e03a859885ff0e444d086cf13490bf603c86ee853b0e4422b829c85f722744fb40198032002217cc7dd015e1f0a17bc7b90c290bd629a9258829f115c0a742e78a9e41da16ac5f7099d024615a8090853f181402c8b0080070134001429d8f222b2a143c2e904e10a0e37186a684f3020c5b3427582fa444a131d16b0f7d09863d6840c84bb4a64793424f81c6236c83b424b92c6258480783fc84931b5c34d42438fee2b2a120d16d1525053e0a78390844b1eb41ad89428443324c2918e2c8397038412141b98372072c707420983ae36b41068d4a840b1e2480f8004840700142548c1683f31e2c7e1839a83a7074c4cd41ed96fa09720a5ca7d029507060e0837c837306e40e5c1cb08e235540fd8d5083bb07e436141d78402081c6b1402f97f20bf40178f6e83a7074c0f681e91b25074e6e881f31aa5072e0f681e91b2907062148427086627820ddcf6120ed06e66d981ff1ad906de171857a836b1e6c90e407d8f9a01f20d9ca4d06ba0fbc94a902483631a7c58541a5856641ba0cdcc6720c9063e0c792871521063e212842f146d05561bd82e9140d053e3fd8b08829b2a342278b0a827f061c2e886288243001427c84ed188d045638d81b51e0904163de916e81e32bdc2578aa6817718ec56d40238046383a057c0bb1e1a02ec30c8019151a2b2c05791f1157203c43228aea81e3107c90489f70326479c48389371e5e486c53340af803218645658a8d0176107c58480f1015e2baa078c59d23e22ae490489f70f2e1be493440d59f4a39242488dfa815f02bc05d40cd8d7a2bf2063c159017902ee00c80bb087a419205dc0c700324194322861900322b2c00c8443088a2c2c05d8aeb088a110c2ce8a8d154e292c512844f0a0a0d5c3cf8737059a11cc3d28af70eaa2bfa05dc01915d6006420f80bb151a2a9c55c8a4b144a113c00f40c78c9a006483240bd88ca3ba205dcb0b0cb22ae2057c1cf231102863988a68808b0b343d2401f8ea21cdc16691150f923cbc3ba89688033007c00c80c7239e110c02280af239e3a640508a5a815f192c0824045803e00963fb81b2803f031c3258019018e111408287cf1d32110c21e80bd0c9a00940578053008a1d748f880cd01aa17ac2f985f10cd21aac4e28577125246ec35680bb003e18f206ac75d00a615d425285170af201642f684e309ba0354390869908d60da4041829f067903360e7856880a7014c11040458032031c2228105008a02be74c80ff0dca2382022c019018e19343e78121008a17ac0578ee681771f3c066895f0f820b1417a40af888610f43e787db0c8a1a043ad893701e21fa2022c019018e19342228e990f9e02f476580af0c7a073c02285ef0e7a02ec102813f022a080c67241218032031c32687cf024217ac77381cf0c8a110c21e87cf0ace11943ed80f08243031c00c864d039e1914221843d0f9e09047548eab0bde1f6c3c780f1865203441b7851e818f14ac078863901e2031c38b926b18cd03c632781e303c2073c07841059d3218a2078c01908ae032c633861d0fa23b2c3ad83370bd617cc2f887e905060c8418c851315c6255c287853d094d0336191831d0d91031e2d79270817b006479491630a1a02f43e7873f23da00648b18f290a1a02f406687cf01e21584408915f00f2031a078c01922c63ca428680bd019a03c4063c647018e) (ReplayFast.packedGroup 6 0x139a0eec1131fea1aa20e7c54d03b9058e0e081628127209c04941b1a0721e441c88a2106162d3450b4093829a06c43c8839113be19340e78443088a27544e6830d0142090c4fa86510e72024c4a7864513de27a432989f2861b11247f94243859a19344f28409114a20344a4864513e5073e3c881cf072106c63c88391036210f40e7c6450c9a1f7475a89f313ca1c245c489f48363118c0d3843d20a505360a68a831e1a073a0a6c1cf04860534531882713da11541ad8acb036229041888ac500121eb40a187c307ae0ed4448889f1e4e0c32188c311036229042128423159e110450f4311829a298c41389ed08aa0d6c20291f1254e2ac43358ac70326102c452880d08d10c3650f84410619090e22b8aca829b05340e7c24315a1053656581b11482073c0a683130622409c1c843138bd60022188c7b10539053656581b114820534567829d07de409c3f38009061f1c2417c41b19596090c56881b1061b1ff456741b1904e27b4226842106ae06c4558894f23e249ec3288ac5158e167c0c98406836327b40d888a5101a228444989371d96298c8208ac50cd62b1c0c984688363113488a91cf143d053e7568193089a1dfc5f1414d8ffa2b2a02bc057029d02f63718fc90be21efa00fc675017a0c3433b8651003e05343fb8af7072206c45ae8aca83631fc4584864d169a2a9a0a6c66d017a03363fb8aea803f007c0cd8739251d007e20287f715720534525819b0842473c512801f0c9a2a9a05ec30d072219d433686770ca22bc40668a6d017a0c3c95a8b0b157e141c3268aad036225243948b4d12062bf44678eb50a4a1114254846510cd0c3e33b8f70817b19dc328866d0cea0c340668a6d02b202f41c840cd95e20e441888b110c962b440668abf1f1a241c7978f27061d0336568859d06b62afc3e68a510f3e10843268f8d155a240c48088cf111240148448b0504ce46a40d880cc86231ff4585430f888228aa186c30d0cee192c50a430d8f6219dc962430b9d6a40e451143098fee2a9a0dcc343038d02d605a81b908f211f46f641b9816a38042478df0826706e409942fd88960bf20dcc65d0cc62b52078cfd1169d02ee0dc80f101750c1e3c09040860b1a1c957420395e6080a0f6c7cf0e7207b2181c5e712010bfe7bc828c85fb109437a427581ee3b32002c00504e90bee00283c685db001460442eb800a4492068c00501a109fe002827e859f0014889409d800a0272134c00517ad094e0028b34849700142fc4231800a26a210bc0051469085600290b2826b001409a420f800a24a2019c00500650826002910e840b001478f4203800a20f20fdc0051de107e6002923283c7001487a41e1800a45520ebc0052039074e0029020839f001489341c1800a44420d6c005206d044e0028112831300143914183800a1e3a023c04711da1ad20aac49909ad053e12584588103058c0b0802d0102036209bc911095904ce57a865715c904b6228820e820b02cc19081d2817706e405d820908e23542078c1fb041102ee0f781d6816b124c4e040a38f3610da049c0af1255016e3ce8b3a80b305dc4db40578dfa1bea02ac4f117c9011e3308bb6803b0ab40964005800a01dc00e80f1008e192c3144047800a007417e805900aa1a34347823113220bfc2584005800a1c4c023864b0fce00742884047800a007438987e72589001602b80a3171e007400291b1181d0016385804700ae0014051801d0f121e2c3c181e3039e03c4326864b012622c408240578176028c0f081e3039e016c221805680b70074389805b0fd24b12002c70b000a011e3ee80f0800b028c00e800509521c6c38581e31e0203c48e7864b08863a64791801d000a12a41c880b5181a011a02bc057003a1e2c3c183fb1eca0b3c19083d4822b040c58c41059a0e2b8a051c0a303c202ea051c70b01e2486407880a3003a192c7dc916e81e300740a740bb803a1c2c3ee814e81470074102829c80b70b1400e87890f161e0c836832115c500962dd898a803b009400e91770f81014e21583a0803b014c38587dd004a01d402d801c804b007401280bb031618c4051801d03aa014c349878b072e1a340ec9035050a2db405d802502021c2c3ee87c10b2e03c48f892850e161f74349868d206a0a145f98bcd0cfa2ce205dc7c301470074012810100a61c2c0c487dd0e260c2c129402580a60074191802502521f04497801c804b00740ea81d9004a1a4c38e870b06261a343c58397050a028c3ee9284804b1c74385831304061e2c3de8319086a0092051c78b072e40d4101800509522fcc5bc8bcd167245040aa8c0680b71c4c1858ebe80a7076c00ec05b14b602ec8d2801d00b6014c0ef83152461014e05d80050952260405d81c9234a007402d82c50e361c740ef831500a604cc8a780a306a1014e00e80bb234a0c8c2e7870b0fba077c18a864f0e3a1e2c0e4841b031a016c20b8f1300a642ac1768183022a070417d8c228177016c3468693003a1e2c082839b1fb21a3c1f791510e160c8c16287bd031a0014254871b0176452c2a186310c9218bc0c68a7121561e2430386510e161f7432181e503221a34347899f131a26d44ce89a50f361cb480c8bb1101a122c4ae40bb820a007402d81f901760d3c09b8013135902ee00e870b06461f7402d868d0d261e2c082839b1fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x44e436580a520622b9a091c59d0d0a1f2c36b81230f26244c3fc869b1461048e508820f14f104162ce86850f9628b458f8391200e083c367895916361d7c03f8a74814f28441248a7680a7029c5688007020a4374528800715a2029c02981230c9a28c2091c00715a2029c082871908f215fa082c0530c9a2c7a029c4050d2a245c3968f6d0fb2256c44187fd14ae28b458b8357059a1e64029847505e1029e8e7819a814b117c58e4007800e473c315864e80fb201c8dc4007800e29443ce86850f960294568859d014e261c4c28a1b14fe1cc41368357084e0b34091807d1f523a3c17982b3024a0414054812710460e0c4f388791116221c0ca8f791d5a219434e91150956201440d83af035901f6213835704da1674365879d1102222403e837f07ae1ecc3e08aae824b0b34213835704da1cc42ce879d102e202c411887502c604940cc82f3110221fc45f888900fa3ab41bf840f222a065c1d381ad0d3a095c2558800835b1ac414a4199820a02a20b1c2cd084e0d5c13687310f3a279c59781970151048e2ce84ff09f20c3a082c427011a142c08240a7814a2b445288a2b1526109c09c40a5814a2ab2051c26d051a27fc48c819111a223a405140a5829a28ac257872f0a0a29443ce869507d609b4146842d13fe280448c891b03220294468888d0a4a4224053904d14f1029e21e9103050a088453684c70359001e0038aac80b7195c7a54007833229443ce86850f961414568859d11de12bc501857112a20c04489891911fa23a48ed85c1011a049400386570bb6177440e886506ae0d644dc929c800f29440cc8ad10f221f2c2ce8a030ae20c043ce8505024603a427d8951122623f48ed891911d217040b184af024a02342c088ef0d0a185447c88f111e623ec46088b31eb2199c0539241040e080402d800710ca0d541ac8373042e136440e8801131226644e18f1912f9085e4a8891b101e244c39386b905c21252003c9510c2a23e443d88f712262474393877913d6085c3d787490d720b2c1f18007051e1ada10bc3db137212fa02dc8c1111e1c9c172805b06ea0de435c87af09b20ec440e804f10020a2c039419995a20664556420fa2c2401a0ccc59d14a21e7434287cb0a0a12bc3978a030ae2254418081231226246427d88fd11d2476c2e08163011a04944dc820f11ee214c00686570bba1b4c0cc420f81d200ec46f88250b16029c2a58547120a2074165880682c7167425785c102e616fa09cc2cd06ae12bc1468bbd0822244c23a922a820b167416683571f36103a05ec64b029902ce286821680af197402b409d95d6012632e8310808f1d6c18987e70ca21fa441389370fa214840238a85062201248f88a8701660dbc54881390e72083c04e40b3817a0b5204ec0170eb61fa441387e7126e1f448f882f90d6616449478243020a02cc13c832d0139011e18981630bae1d6c3f484490fce1944413893706222974546814300121ff43df8a910dc61ce45458047150e1f2c2cf8ce31202179c82c928f146d011e18981630bae2a3400487bf0dc62a2c3658827126e0c4452e927b0c822a04023814c82c7175c18989370a420cf452e8a890f5a050c1be8641029a166c2578377151205343cd8685126e297441387d1002e473c0b184c9142635945c9848b1b1e44fc92f437d86261d6c3f38651150e04e4325837795220dbe3fe8a8c867b209c188413995122d340a640bd817a169c7d186190486180c81691d9027604e216ac5a71f4618640eb82430c060b5477a838923b10c4e4b2833d15210b4616891e8861f1e6c75385be86130c2455641fb829a2bf44ff8aac8227044c0fd81e483a706041b1407980f2074a00cc30f003100a60148312835700a40d542038052080a08ac02902290db6014899686d300a494b436780521b7a1b1c029147104a6014812886c300a4237416d805205b216ec02905b90d760148b1886a300a41f4434d80522c521a4c029127109960149082819700a4564408780522b0203cc029156901de0148aa280eb00a47724039805200e2015c087005300a44d687f7137500a64d680cb159a01dc03c89370056192c9478029053a0fe45b1402b8eb601d403c87110e820d447b34029a51e00a40158eb5088a19348df4243846e092a00cc0170f861fa40048019048609921a3c4e31f9108f6067823c84c71d2c28085810aa504e62e7813904c61f0a1a0c1930b3e0d6c22a8b2b0fae101a04ec09d01b1015e3cf859d0f4e0d5402b40bb83f2085405d431193ee0c443fb89fd0c96024a19ec64b05390cee08b8fe486731a8c1c682ed040a12820ddc10f0376057a19bcbeb02550cce27d817910290cbe2b58fc486570e4c1b54329a21a41da116c3a902d241ea0f1c17709fe140a0ddc5ef03c5068e06f81bb0e1900c60b78030813302642af8ef512ea3f1411681a322161382193c55b1f890c963f1912305b70ef42f7818285a70b2453841ab8c9a10ec0d582db08c2066a0d5c2d306da06ac7da42d388761a8478d87430faa0b4c0688ea085a702e421d82d3211a1a8478d87430faa06bc01c82090976458c2a143078f5a0c1a191c0af0f890c6608683ad02890c5602580e50076140a189c08705924aa2121c0af1d6a1f0416386ed063a090a188c5ff13ed0c3609d862083830704410430b92761daa121cfcf0ea6) (ReplayFast.packedGroup 6 0x13dc40581d503be2ee40728b36804300841e58c15078630141e4801d184a04d4493814b18560af423a847717e22ee40be80ff0055052e34386850f760ad427f86dc826b16dc6128b230d121a1445b81830b922d7c60c40678d121a142dd84b480430a741e187c3003b06040338021003a2f741e18c0520520ad415682b118562f2c5f88b97069e0daa00ec021003a2c8c153813505b6301209ac2a7055230149338c2a8043008400e81810c45008609a839f0d161a1c0108bdd052621f446580670d12175c2f981590bea309c60e827d09b630842a2854f16b6424413a81e4826b0e7c345868700422f74149887d11961a2409a85d70be617d46138c1d04fa136c61085450a9e04ee2668b5a826b0e7c345868700422f741498877009e019c5bb803d0d1206845d1810b0263200c053c08d03b22cda04fc2b9010d01be2fa8c1d00a200a409984f30bc901b607680eb18422fc415c836280430f2400e8b2303060604036401d964600745dc80210b8a085417d809f1809008600e8bb90b6e019c5bb839f0d161a1c3428c190042029c1e1813117ba01bc1498877106e22dc85d8983020e442460e40a7980a170c00e8bb91646029a098c02103ce00745dc85b700ce2ddc1cf868b0d121a1c34283c317ba01bc149887710f220dc45b882d012e42ec25a8ba3002201ac11380c316b501be15483f5185500862db806716ee0e7c014868b0d121a1c342837120520f0c5ee8131106a20ec43a88bb052601c425a401d80ce2c8c00e903f00dd00762db8b23026a30ac0948bf1003a22a40938c190b8a085417d8c0508ea305200ec135185616dc0338b7716461a1441f887302962e8c0d085ef02763064010821517960074602413b822e084c8848c1d0342175c3448687024e13b431f4135826a16dc0338b770276306409388b5115220fc0a588c1174604cc0d0414b805242b209dc39f16461a2c34385c5042a301415a829317ba0f240c141358b6e019c5bb802916461a1443b887d106e21ac45b88cb024e30642e28215180a00745e58021185604cc0d090ad174504ce34486870bae17d460e84f309ad008609488ad048a0b0c01b825b06a20084905412f854a0aa45f881291855049e3448685096e12e429086bb1841019e03381d5177101be1188fda80cf019c6028b2300de105c2e380a785f6027e23b8c1480df060459182eb027601b62f7862280cf2c8c19283c1077a0f0c0ac81350a760c32014cb230d161a1c0368029177205bc0bb817502d22ddc6128c051716019c1cf83bd078604d45ee90a30165019e0148bb902d22e2c0b78b77021e05d46028177184a01bc0b28b230d121a1c342896b0376456c2eb85b70ba230743e38c188053029c01480611716059c0de8b7680c3084c19d4029814e019c0378689174600a4602817902e205ac6128b7717162d143f1896b184e079c10d85d70bea2d6c60e805d8a9e0ca2014cba303aa2ddc0b38b8b02e6309408580a700c20174037806d02ca2c8c34586890d0e1a1404f83710382086c1288b5b0052023c61588031002249c41a86dd0f2204ba04fcba303aa2ddc0b98c250216018402e806d0d161a24093892510ea20040478b5b013e02945ee4127814e3fb4615806f00da1a1c34286dd0db61ec41ff82c5255502ce34586850165029e0538c2502e6049a059c371072602ca053c0a71716059c093c1d516ed0496046812383a22cda082c08f01b306f45d140b384e62f2a053c39f00ce01b43458687014e079c109821b17462d6c04780b317ba0a4c1a180c28167029c0ac8b2307860f24602817116ee04d48099252814f0e7c030805d00da1a2c3448687014e2d6c0598107022e043c5d18b77011e05c44018c0510ee0f0c1498bdc81670e7c037806d16461a2c3448687227a44242eb85ef183a0bac26b88c910f60a4c05940a780de01b459186890d0e03cc053913d2212175c2f78c1d05d6135c464887b014a02ce5ee83c30792301409a817116ed029e037806d02ca1a2c3448687006a00b40ab810f01b22ddc2a28171180a0f0c5ee829110fa232c26a8c1d05a6052a052c68b0d0e0a4204fc0f314e501fe229844d08a22a4c8268a6c80a71fdc5124039a0e609ca003c0070c9a014c01c8a97153100e600381ab16221cb401c8a5115a201fc0c880a5013e2872052c1910e5a10cc803858d12b61c1428388831f520d14561407f95a22c44396803914a21a5448b904d00fe1f644ac8889145609b4052908914c102965288ad1162228ac1368695122e1cb403f87d912b222244ad8f79209a167434287cb0f2e029405383910ebe29d2053d04d0d2a245c84480a6814b09b439687d912b2222482680a521122772052c20f0d96450c1a98f910f31027e283858d00ff10cc515403996221f2c34a8ad1122e16745288039000e01fc803895912b63de404f820f0d962c14536903104c22b7a04fc6cd20b229d203fc7d5041228aa01cc07f000e02cc39287d50412294434a8ad1122e41343098191083e2c443ec858d12b62554382888311fa406451586510c26107c22d904d0eba0b5c31583cf1f5212a419f8923066a027c14c80a5140a04cc0578515053e055c01c40a584da1caa03fc7d5000e0824528869515a2245c082812300fe1ffc5178b21014a083a091c59d0d0a1f2c0918a2f164229dc2198eb9041e)) (q (ReplayFast.packedGroup 6 0x2dda016c001184a004459181c103ce00545f880eb000230940c0801100522c8c3458685005a2ddc4b585d10bde06ec20b8c0506e20bb4158824d10c22f2a016c1e7005a3074028801517e203ac0008c2503020044014803d049a21644608875006e16dc9068c2700de057c20e8087006a2e8c5a9808d166d01be0c086890d0e175c09984d709b630ac038854f014a2d6c5ee82bd0d0500de01481e7049a216c41b88591182060400886890d0e43c404b81071746057c90782270bae309c5ad854f09b500b60008c2500222c8c8ad8595023604648834001802a2fc40378bb9005a00dc000813502fe04aa09ac0110fc600ac4a980fd03c900de01e803b16ee2cdc0bd80fd005500060008c2b09fe00545f882b303ce00b40378bb901d6055c60e849d006e054401580f716b6012c0f1403780520bbc5ad804b0a0500060378bb9002a2fc40088b23026e00045ee8135183a00dc0ab82b1055630145e5817f04d20b3a01bcb23007a00fc0a58b77179600dc19c88ac82af014407580290d121a1c40588c109ae176c0a9cc27046e00ca0a5c03f00762f2c3f98b36826b12742ae8533026900061528000826f079c00a8bf100de2ee4075801100522c8c03884f1183a12742ae8533026a2f740528875112d04d683386bf04be128c0c4402d802a2fc40378bb9005a04d461582c9025504d615084ff00022f7415d812b891a3012000c1e701d600a4000809f96b608cc019c47b18290006027868b0d0e0a4443a8879101620b400080c2805b0a84042808300de2ee400a8bf100221a2c344895302b605843f18ba3005a041c08c85d716ee00cc01e8c0506ce29f46158bdd09fe013c04f833116b603d6047880080df00545f8801100521a2c344817d10a2018408082a1174601bc8308fe50fc6175c016810702322ddc01e8033180a0d9c53e8c2b17ba13fc027809f16b60384047894a813f1a2c4ba819f183900ce5bb86870d0a00cc61582c3172e2f2c07a8bdc806700b42eb8b230d121a1c27f814b124a230426b8033183901be008806117460a840be801517e21a2c343821d043630545ad80e102a620b443c88c505222f7415d8b97180a052c615401580221a2c34380150206027c602812b177205f4428834d01620a8415f8c2b17ba2f2c0378c2502962494493887510d60a4c0b183a316ee305410e87e280df00440378ff7043a11e460a412b802a027c048c091180901be081818103a60d3405882a1057e30ac5ee806f1795027e16281668123091c04840218bae040c014817b06d20d3401580b1180a30ac15082bf17ba2f2c0378c250f7613fc09b814a802b00546028021012312445dc40878d161a240af8161020e079c40088968043005460280110d0e1a140108c250252021c04f8c2b01220afc5ee8bcb00de25ac5bb80f586f6290a037c03f0d0e1a14099806f07ba2322010c0ff02fa0054602868b0d0e02c40158bdd05420b1c615814b218e249200ac2c50c5e308400880290d161a2406d80ff01ea03ec5dc8b5b166e012c045803b002a309427d802110162004083831503ce3eea00ac17f00222c8c00a8b770ba206ea00ac03b0116012c0bf801100522c8c34586890d0e005461389bd241e17cc11b8ba302be3054085807b006a01f460e84e90b6e456419790ee804301c407d8b3701ea2d6c04580ff1772036c0bf8c21002200845bb81cf184e3cfc59183710496079c1159153174500860088b230d121a1c3f1896b03ce175c00e838903c2307426b8833219500760f384170b6e2f62008c02900422f74008817f078230540958c19003a0a841528bf104ca03fc07a80fb17722d6c59b81f71681007609a8b77007a00440bf802117ba013c00e8c25073e00a434586890d0e0a4c43e887510f6232c0ab82c102ca2fc40b38c2109f643e440a8b3701b603b40718a7117722d6c60e821b2122151426a4167820618ba0b2c01102ae0b041cf868b0d0e00845ee829310ea04d45bb803d07823054027801d184a00a479b8c2110a211ec5dc4157873e1a2c343802117ba0a4c43b886b02563064008817f003a30943428bcb0b620b7c0ab84fb09fe3084615834d05922fc413582e9166d055e1cf868b0d0e00845ee82930d0a004409a887d121e21ec5bb803d025630640bf804f003a3094014881501b60d9c61587b50db904d60958c1900220ef40108bdd073e2c8c34586870d0a043c10284171fea0dc45e582a3214904ae008802117ba0074612839f0d161a24343868509ee055c5bb810f026a0a8c5e58ff50b6e04ac25a4157803a309427b802117ba0e7c345868700ce04ae45e887b052d00460108bdd003a30941cf868b0d0e3014153829310ee22dc0ab8b7700223064056c4f700cd0046602802117ba0a9c1cf868b0d0e0a4c43b886b02ae2ddc0b18bcb20520074612887d121e052c61588371eb200a412286a3115a0b7c01b84c5241616dc29080b902562cdc00880ac82c71a2c342837b04e5055e00e8c25180a0e7c345868700422f74153829310fa243c0a58c2b10ee3d64591817b026a30640ab84170b960bec60a8477177206f40e88ba3166e00ec0b182c705862fc41f28bca82c70e7c345868700422f74153829310f6013c00e8c250056214406d83331841055e19c8b4a826b0e7c345868700422f741498875009e007461280290082) (ReplayFast.packedGroup 6 0x1cc150801b184a00bc5bb818706c63084010828116b5008600d8c25005e2ddc0c388b9104622d44608041006e307401080fb00862cda01bc6890d0e013a017c041115200145dc80330036309445a884100022e2c02680290d161a2408488010112470449a839f0bae00bc0398039006e2d6c5f8808b166e03ec025835d1809013e2a484d4809700045c582a7074a2f7418e8c14805f00145dc88a9107e22f44388001171601a407580e501da2fc459b8c21022a003c602837102c614e40178bca807300045c58033126a175c8e0839f009a00a4039803717e200e41908c14807300045c591c1075a0c7c5ee403796460ac415282b3055630145ee8c2b17963fb412c9267070e01dc0c1403380022e2c026802903e207cc5ad8c1506422fc40758073054a0cb45ee401b800a2ee4454883f00022e2c00d8b77021216ec85d40318bc20252016c0e5038a2cda00dc041116a22a40028bb9003600960e48ba2803721040008b8b009a00a434586890da207a408686e10bae17840a28801184e30741cf808f011a2d6c59b856d212208e460a831917ba0c7c7688bf1185603ac15980728023077c59b4005916a01040088005184a16ec0068b76800b22f443d801d1172208c45488b5008200045c5804d00521a2c344801b1842001406d80ff01e603e40398bf116b62cdc09782b1055602ac0458bdd180a2f2c16f8801065604245bb4005803630840c588bd10f6007445a88c1008200045c58021183a16e4613800521fd008645488bd00022e2c02680290d0e1a1453882a100e6038c0778b5b17e21ea4058835d057e30ac5ee8c0507ba2f2a00dc18b117a21ec00e80110b6e22d4460890900022e2c3438685020200ac314925305421ec42eb86dd012a30ac00d8c1c803b00045c5868709ee13d427c84ed184a30846158c1d0316040400dcb9706da2aa400acbdd180a119c5e54011915220fc0008b8b002216845bb4011916a0104006c00117160134345868903a206f459b8ba3011a0434400400580022e2c026868b0d1208641118ba316b6043407a400180022ddc0ea80048003004400280611746000460c80410d161a24085800d04362d6c025808f100222d40568c25024e16dc929800118321a240208011000a01845d1810b001a086c5ad804b0d16023c40088b5015a309400d88cb0d0e175c2fa809518390036008800500c22e8c0858001183200a434390610bae00344618095183a17d461285bb21c202b2006c011000a01845d1810b00023064020868b0d1222dc0568c250bea30740288130800b0014008800d174608a41158c15184e00845bb896b003a175c00a8c1c804300140068ba30456309c1138b5b000230640168c2509ee2ee40148067116e216c386400d800230640168c2509ee2ee40068b770b76019c86d8096801b000460c802d184a13dc002801100521a1c4b585d7004a2d6c1198c15001a0076008896b1772007407580ed17e20084610401d802225ac2eb8001183200b461284f7000a2ee4591801d03c20e2423b8c04804b00444b585d7004a309c0008c19005a309427b800503ce2ee4020802916461a2c34486850096037c00e837100ba30742fd81e105da0e245e58c05055a00e2012c001183200b461284f7000a2ee400880290d0e08d45ad802516ee25ac2eb85fd001b003460e88f111820552016c0051772000460c8041002200a40c0802d083a2e8c0188c27046a2d6c02580df011e021a018c181002200b420e8ba3177225ac5bb815f020e00140f38001183200a40188c1d151e15140d180d716b500c60148685066e16dc311402d800a079c5dc800118321a2434386850bae17cc2fa8c27183a13b40aa88c3115e22dc416890b0966148400a8ba3005a2d6c1198c1500621f843334031983a15142a3889b184100b606f82e6802b000460c84ed0d0e055445780051772089c1148b5b182a153c1f34005977200440028c2523c226f45d18c2703de0c42002c0110fc62ddc0008c19005213dc2dd8067116e22a4479883f0c1e025c2eb8f17174500060008011000a3f9408c9061164616cc0c14005802a2fc42498bb8800300545f88011000201841148004800300545f88001184e087c11b800580662ee2000cba3000230840168c2509f6079c0088029164600dc60e803104362d6c2a680c9049e20b429088f524b216dc30785d7000900c65d18001184200b461284fb03ce00545f880ef002200a45dc804f04662d6c018854d011e2ddc062896b105a175c137404f80662fc201bc001184200b461284fb00521a2477d85db118223c4006402d802a2fc40088b23030200b45dc804f174600dc5bb85d1037604aa027c1e7000230840088689241e045c40c8227184e456c2eb8b5b183a09f44198600806f00b45dc801517e200dc047809e806f042c0168bb9007a06040f3801517e2000461080ef002200a43458689006e2d6c24d90f110b216dc4008051009e30745ee8a8f1326033c4fc40378002308400a8bf10062054a016c1e700023084008868b0d121a1c030821d043e086c5d18c15184e2d6c03d804b011e3074064915b1056041c0878803007a2dda000c01517e200445918001184a00b45dc885100c20a845d181c103ce086c5ad80e1011e030c41688af10da21e40528bdd05760adc15e8c05179630ac0b1813312d6))) (q (q (ReplayFast.packedGroup 6 0x30940148b23093643c442c885b0b6e230442088372322003c2eb8371006e30740258620806f13bc01b404b9f8a253492c915721360fb42b592110a8224c413f402f974601640468b37009e20dc4278031177200045c581e91842001460c8011184a1c043b7877b0b9a14fc0ef925916ee307404b802f0b7e012c2f188e311fa3ab431690ab033a301423b870280b300045c5810d009a1a2c3448803009f216c0188bb900022e2c0f48c210052126a018c005183200446128c2100022e2c02680290d161a240c581c3174604340ec8b37007603a40468803100220d440f804f16b603cc01582a10062204c5bb84ef248e42b460d8c1c809f00045c5810d03fa0102018c6890d1600045c581c3174604340ec8b3700760134046880310ee30840748011184a00a404182a1102600b427e8c2a805f1a24343809a802300045c58011177200bc084810d01b22dda017cc2100222ee4018802f0066013c0008b8b03fe07f460a8b5b09f600045c5804d00521a2c3448a0f180a0bdc47880a71001013e01e803b02462dda017c03100222ee40008b8b005e2d6c0fe803383862e8a018c011177230840188b7700022e2c019810d01b100ce6108011177200c45bb803316b600bc02781bd024a2e8a017c0011716177c0178c26809f00045c5804d0d161a243608843009e200a019cc2100222ee40188b7700660104027c03b024501060718005183200045c5804d00521a2c34488030072210c2a28549028e30742eb8fc4806700c40828b768063001460c80011716013401e81090066309c01885d70bc200bc60e8b5b1f8a038c2a280390116023c59b81bf174500e63458689144d00c60008b8b09f600c2019c0011716042427d800518321a2434385df234224d437f81110b6e211c60e925911be148472b8b5b0f721ed460290a91855004661084fb00022e2c076801116ee00cc61385df03ea0102019c03d000a30640008b8b00722cdc01980410bc2307402785b70a7e4962027c00121fa2e2a020c001171600c649a8031109500ce0008b8b03ce07c40198b5b1196424400e856d183900e60008b8b007a00e402081f116b600bc018404180022e2c084803d009a00a43458689049a21644208801126a022c0178b5a807300a44318033049900c601480d2802300045c5801103d20092017c005183200045c585d70bc2475460e40118022308200ec6890d0e178426b401181da13ec008814d0f220e4402c8609000a30640008b8b1646175c2f08c1d129a455c84d8773233e1a940ee4011800a174c60c40058d121a140028011184a13dc05684b316ee00e40088c25000a02b45bb800117161a1c0e48ba3021a07545dc8021005e007460e402fa18243b4018401d803a00140088c25015a2ddc344868509ee12cc29081d5177200840008b8b03922e8c0868041009a1a2c59e90e516b62cdc04788031056071a00ec005002230940568b770d121a1427b84b30a4207545dc802100022e2c0e48ba3021a1a1c2a28055183a2cf42ad8b5b184e177c8424011800a1a24342802f1842013c5dc80110966148435d4011805e30840278bb90316040401582a100222ddc27c84ed003a30ac60e887706da2aa4435805d980a058c5e5404f805e30840278021800200845c5404f80222ddc0178c21008200045c5804d00521a142488c05031a04546148bf10f621ef40758c2b0eca13e40d2402f80222ddc00286890d0a13d42598523166e00bc60281d91772013c0008b8b03d201460e68ba2809f03b43448685000a13d42598523166e00045c581cd1746454c8f183db062d012e0008b8b01da175c875402f8d121a1400284f50966148c59b802f03b22ee2017c18d0d121a1400284b90b6e00bc85b8c2a805f03b43448685000a13d42598523166e12e42db804100022e2c02680290d0e3ee43d880b705660abc5f88ed71795004600280410d121a140178c2b09f212cc0ea8bb90022301401c80011716013401486870d0a04545f882b301d601cc48780438eca1b6a008c1d517721a243428005005e30ac27c84b3030e00045c58687056a12345f880111842040c1b180b1057e2f745e587b708ce1b74487887c805f061c00286890d0a00bc2598521008630841a68bf10096301424686bb1771012e3de91b080871a143448005005e00442594039984200462918010805f061c345868500e213d42768c21183a0d345f8801b177200740808877155221ac5e5827105d2048a00dc0011716006c010c1e903e207d45d18b5b1dbe309a00dc01b16b62f4c048401b830e0d345f880011716006c1b08b97180a072c5ee401b8d161a1c07e8b3700362f740dc829080371afc8218090800b01040008b8b117a22d4454887b105220fc0028bb9003601c427b84f509f213b46128c21185630740108b77005a03dc07e8b5b166e07c40e34021908200045c5804d0d161a2408480211002079c0f8808912ea2d6a016c00117161a2c343818706c22e5c602893317b900860008b8b2382003c1cf837107b23fb4602401b800a2ee445a8841115201040008b8b00363094019802f16ee061c01080eb01da01b40168bf118422f745d18115045a3012010c02f16ee0104454801b184a00045c5804d005201cc150802117e20ac415982ab180a30ac5e587bd07264632010c0011716013401488a90082) (ReplayFast.packedGroup 6 0x221401a8a3a8073192c14e80930bae19140f3851d089200948e78a21148e2ba40508028806f191432886570cc2253c55b40298c9a009e7868028804b192c0138093029a110c326829d004e3ad42eb81e7004a4a3c38487e70ca219140d88037029a0a742218eb500724a3c38487e70ca200ec5a68f0f151100ee3268f0f14f500e63228f0f150d00de2eb864523f2108c000803715d206d45324037859a221449e8a5e804f110c326814d0bae473c3228309006e00e45788a2b068a4a3c75a870f15fa12bc01f86510cbe1e8c01d84c9004e2a4c2118e4e807f252448188cf095e06dc61a403b8c8a110c89987a280731fdc01bc64d06120a7422187b1029a473c3228a251356269c5758b0b0caa2eb448188cf1d6a2bdc257834b05c630d201ac645059a028457486af154900ce3ce92bc805f473c0174031819607e410a80cf047500be7588120805b021437483f10f8a0c8c311402b8f9a1d2c2809273061500a60238a7a804f3ca478e40058b361e6c0024025a39e110c0d9401b9616289400d8af680431c1c3fb8afe803b1ce400e92590505007637186c706d63c0a00dc44f0141005632b834080230d6c228859f0cae064c47f88550259003e07884c8801b1a143ce83550ef900163e6822480071f0c09487c08003003c0028c19002a00845dc85310202164c2a28011184a00bc0008b8b001a2ddc0848003009a1a2c344868703b22cdc00d8c1d09b6230c401808d0065006e007855b0036309a00ac6890d1600045c5800d16ee0424001804d0022309401786c11086200c0078687002a151402a8c1d0ab6157c6138b5b0036023c0288b36802b1a243458001171600345bb81090006013440180051832003c5ed8b37011600745ad4011801e0054008813a803b14c444d4015801e00445ad80f7003a30740008b8b001a2ddc34586890d0e15142b18c270bc6136c46488cb10f6212c49a8bd1041a2ee460a818b065a00ac9568bdc8023007460e8011166e00045c5800d16ee0424001800f009a1a2c344868701ba022c404880310f6230c01285450072136c00a84d50042050c615807117720a4c0c58101172e2f72012c6890d1600045c5800d16ee0424001804d00222cdc04588031056071c00780011716000c0068b770212004459b804d0d121a2c0458805104600845dc8277123d00760088b3700022e2c0068b770212000c0078005183201343458689093a487c613801b09ca175c00e8b5b0116082c7a6401d804a001460c849d00222cdc007921f184e006c27285d700022e2c07b85930a4200740f3820104ea2e8a012c011166e003c0028c19093a487c613801b01ca3cec5dc401d801a2ddc0008b8b005224d449f8843004e3d645dc92470b7a2e8a00dc001171600345bb81090006003c02685450abe2d6c06e808b041600e200ac6890d0e13cc26a4011801e00148bc8c18801b001460c800f0d161a1400e81870ba200940068b370a6a03f40088b53099200ac5e580352406463c16f900904e24284016400d800a306400e85d1030e003c0008b8b00521a140068bf1022a040c1b180b1057e00546028bdd179621dc43d83a910d621248ee862306e2175c09e81070291003600d806b000a306400e85d10006003c0008b8b067e00c461584f3183a127492c921f0a42309c01b881f1eb2003442d8027177100de0078005183202a408f808d16b602645d14031804a00740c3868b0d0a00dc4188031005600b41618877179621ac1434037804a001460c801d0ba2000c007800117160134345868910f621c4016810101ee2ee45ad808b006220b44028107231e02cc0954031801e04045dc802101ee071c5ad401b804a007400180051832003c0008b8b009a00a434486870062230443a801517e2039c40a8909006e30ac01681011772006c60e804b09ad00de01286870d0a010a00ac01d030e003c0008b8b0d0e0454081836301620afc00a4031804a00740018005183200045c5804d00521a1c3428925101603940738bb917e204a409f8c2b0f621b72012c005183200742e88187001e0a841b18bf105620acc1558c0518562f2c351897e803b003c0028c1900022e2c612802f11ba3074278801d03aa232c5dc884b0da20092017c5d7001e001460c800100622e2a001c00f000a30640008b8b007a00fc01d806300ca017c5bb8bcb166e07445dc80210022309401785b70006175c018c5df0bc2309c1938c1c805f001460c800f007a2ddc01f8bcb00762cdc0088c2501fa14d434389a300022e2c17a827b1fa213248408c1d00ea180c61585e1180a1dcc3dd8994802303f40c385d104f600aa007c005183200045c5802916461a1c3428c21002230940188bb901da003c01e803f0076018c5bb8bcb166e061c2e881c5174607a4875849b0bae217431288c50f62104c615833904a5003e6108031177203b40088c25000a30640008b8b00521a24020800f184e00bc5bb810921e209342db885910b6217c460884110d6237c16c9191183a175c01b402f839200ba025c5d71691003e007802f045e0c44020c00f00622ee40008b8b03e63054190849317e100de24e8fc524b215142908f770b1201c461590c324ce0172007c02f00622ee4610800117162d6c0f881c916ee0424020808b166e00045c5810900622ee45ad81f1184203b40028c190022)) (q (ReplayFast.packedGroup 6 0x6a001c7d10e8602e421f800b2046421c0014011832611341ad801111fe1244022400d8ffa190c0004005807200d43fe80010c8600243fe803f004e00bc002879f002a0d6c3e683110eda00342ce88e51142006c802801f0a1a47d4339894500490036453876c801702e43a1843f05a2044c03c4009904e00d2002c64902990006011893700324a24010802906b6002c00f80190002002400e831108aa050c01b8591003600c4330803b008600141318cc511aa236419088571126360c108848d2079001600f814308ae1ec400d866108aa0d6c3d6802d0056002405f800509963f142a88d9911aa13dc44988eb207a17a40bc83df1e8d00160a184570cc21d2c22a87ad0f9a366c2ec84d1004a010444a803305120014006814d0026009a01dc009226a13aa01bd27b003100c62c883111b3a3c5c83080811bae385c0f58d08803300bc0058019003e195c32983110806006a00cc00b003e00a400e833d0a0a008422a8018800b1eb41ad86850f360014432825d009638a44a088d51226183430588910b06405c18d83b680331eb40a1863308ae0c0c02d400ba3e21d1c00e80472412005400d802d06220124017804d001600c4009801880630d6c2258501006200dc3d0876d029e228c45088a5110e235c449880d04c618d428480c10ee21ddc2d289f100760ed41d98255028200f2026c65b005d012600a801d073e00849048311009206a4017404987b2009c009814d0896064c93189071e5e12147fd401d803a1ff40034045912240f2021c4550286364a01ccf0d00690006321927b000e1ff400040318ffa009a00ac937000e1ff4014400b8622064c023800a800f01140a680431e1a2a3402187d1000e079c024862b006200540eb803906a63fe200ac00700620124026801514cd013649b8042807b00f403e404b86aa0c1a021c0431615001e1888827000d01265758641029a01160038045151a00c449b88271d96299c188865105fa0d6c56c8ff90cd62baa022cf0d000d010e3ef800680831b8c3df40058d0a001201fc7fd004100ee1aa83808073027401c91f1161500e61888aeb0cb62ae200ac01515b1003e0078a1308620082007c425001d0006000927c806f00040c740358002319a005c001001500ce0008afa80630004584402f80022bba016c001136500ae00089ae8053000453540278002293a012c0011605008e0008b1080430004548401f80022b7200ec0011555006e0008abc803300043274017800228a2007c00124fd001e0cd8001800e00048e78a24800f02f432685b7001e001c00091cf0c8a28840498a170f423c34509400f801e00048e78a08801f001c326844300264a3c38487e70ca2000432281b10299001e0038001239e014a003d1a3000302f43268aed000e00042db800f0c8a1f3c5698aa1150e2bac39b87cd059a108c3fb834515e2024c8f88019089a2adc2c883d70a021d2c2c0802b24e61b2c45588d31d963fcc3df84950ca2090c057811d04c5001e7868001000e191406640078c8a2bc2000c00724c20002003c0250002001c0078021048216dc14e88850622031c0ac85b7053a473c32280170e7200748f78eb505f2007c05781db019608f47d040178b6e0a748e780230fee006c5254007804a16dc0498885008d000601287370b6e14142ce87cb239e0a740008017004e10b43cf8007004629b439c801d06aa2c2c58286870e9241643d583051fa62334133903305c5001e0128001002e001c014843d0fee16dc0138b990f3e1cdc282859d15ee0a748e7801d0482011457f40298002005c013802d08320c4402b87f714cd009e0178a50800f16dc0038027087a00bc1368c3508320122013c6850b3a1f2c016841f004e28dc52e87a70065009e3cd868502720b340ae8a32804300c456f4017800216dc14e8025001e024c00b888500422a14522843d1d6a028c56b4021910a47c401080271d6a10f402340279e1a2a22010c1e70b6e0a7400b8b4d0ca2196c9538a3f087a028a000c5b7088600940078027000200b41af803105ba0d240148191034e06bc22491db0092080c481880d1ef2259c01087f705361d3c57b40318fee2b62016c59d1d6a1fdc57b8a8d14ce1a143cd842306c900062db829d08861cdc28287cb16162b7c536802d1526108c1668f270002228c48a857b0e961d2457e8abf068e2c12016c5b716160b740c891db1206233c0148afd03f615ec25782e280531ce40b640278b6e00940498885004d00962ce85b7001e2a7c0148a7b08460b340124029954e3c3426f4025954e1fdc55691f1012649a454d400f8c9605340128029001e008c016802f8fee292a016c6450c9a0c2406691cf175a1fdc4818a2505fe2bda011c64515e2001c57e400f9d6a076c21e864b0c8a19348f7829d004a1ce401485d7239e1f3c0f6800f1fa246ec2608b7b005a008c188803500621f0c01780b4806319143e783f3077a00c433d823e806b175c01487390c960094322864d23de3ad40ed91cf03da3f448dd84c1087a1f3c0078b7b0046119418840238c8a1f3c0f3807f0f4619fc01180bb01a20352014c0250c96175c8e786450f9e19340148eb503da10f42608185001d00a6325829d012600dc326814d239e00e401485b5142d00a601c864b053a024c01b85d70c8a079c28e84490c9a00940a680290846) (ReplayFast.packedGroup 1 0x70fee00e422b87fd000a004c00483110002003401a80151fe60e7c76992a70ca2000c01f802f029a005c007859d059a0044934801f23e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30138 : (runProg 6 (evenMask 217) (s30138,get4 s30138 0) p30138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z718,Z5044,Z718,Z718⟩,⟨(R Z1445 u96 96),Z6484,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2238 u123 123),Z7435,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R u68 Z168 68),Z3530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z913,(R (R Z5535 u48 48) u112 112),Z913,Z913⟩,⟨(R u32 Z1617 32),Z6771,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2451 u112 112),Z7705,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3737,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1116,(R (R Z5844 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z6990,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u68 Z581 68),Z4420,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1311,Z6162,Z1311,Z1311⟩,⟨Z2033,Z7231,Z2033,Z2033⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z739,(R (R Z5165 u48 48) u112 112),Z739,Z739⟩,⟨(R u32 Z1501 32),Z6545,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7501,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3593,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z970,(R (R Z5680 u48 48) u112 112),Z970,Z970⟩,⟨(R u65 Z1694 65),Z6826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2599⟩,⟨⟨Z436,Z3787,Z436,Z436⟩,⟨(R u87 Z1163 87),Z5872,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1924,Z7071,Z1924,Z1924⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z624 u14 14),(R (R Z4652 u48 48) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1344,Z6246,Z1344,Z1344⟩,⟨(R u57 Z2097 57),Z7281,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z755,(R (R Z5375 u48 48) u112 112),Z755,Z755⟩,⟨Z1544,Z6622,Z1544,Z1544⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7633,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩⟩,⟨⟨Z296,Z3642,Z296,Z296⟩,⟨(R u68 Z1010 68),Z5740,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u100 100),Z6908,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨Z1195,Z6006,Z1195,Z1195⟩,⟨Z1969,Z7126,Z1969,Z1969⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 Z681 78),Z4690,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1373,Z6326,Z1373,Z1373⟩,⟨(R Z2161 u46 46),Z7336,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3473,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u65 Z851 65),Z5463,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u87 Z1594 87),Z6736,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2419,Z7660,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z340 4),Z3696,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1079,Z5802,Z1079,Z1079⟩,⟨Z1805,Z6937,Z1805,Z1805⟩,Z2692⟩,⟨⟨Z544,Z3882,Z544,Z544⟩,⟨(R u121 Z1270 121),Z6074,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2011,Z7192,Z2011,Z2011⟩,(R u64 Z2868 64)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4977,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u32 Z1400 32),Z6414,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2198,Z7399,Z2198,Z2198⟩,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z722,(R (R Z5081 u48 48) u112 112),Z722,Z722⟩,⟨Z1469,Z6498,Z1469,Z1469⟩,⟨Z2242,Z7447,Z2242,Z2242⟩⟩,⟨⟨Z175,Z3566,Z175,Z175⟩,⟨Z917,(R (R Z5566 u48 48) u112 112),Z917,Z917⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6781,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7773,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3750,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1120,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1120,Z1120⟩,⟨(R u53 Z1888 53),Z7022,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u68 Z589 68),Z4551,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1317,Z6190,Z1317,Z1317⟩,⟨(R Z2052 u48 48),Z7236,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z743,(R (R Z5176 u48 48) u112 112),Z743,Z743⟩,⟨Z1507,Z6558,Z1507,Z1507⟩,⟨(R (R Z2294 u100 100) u112 112),Z7515,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3613,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u4 Z980 4),(R (R Z5690 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z6837,Z1712,Z1712⟩,(R Z2608 u122 122)⟩,⟨⟨(R Z461 u14 14),Z3795,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1167 87),Z5962,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u110 Z1952 110),Z7083,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1349,Z6282,Z1349,Z1349⟩,⟨(R u121 Z2115 121),Z7295,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3428,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z764 32),(R (R Z5397 u48 48) u112 112),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1553,Z6664,Z1553,Z1553⟩,⟨(R u110 (R u78 Z2392 78) 110),Z7640,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩⟩,⟨⟨(R Z306 u23 23),Z3649,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u68 Z1016 68),(R (R Z5768 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u100 100),Z6915,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2665 u123 123)⟩,⟨⟨Z517,Z3841,Z517,Z517⟩,⟨(R u32 Z1202 32),Z6030,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,Z7161,Z1984,Z1984⟩,(R u53 Z2807 53)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4905,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1381,Z6358,Z1381,Z1381⟩,⟨(R u110 Z2167 110),Z7341,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3488,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z877,(R (R Z5491 u48 48) u112 112),Z877,Z877⟩,⟨Z1598,Z6748,Z1598,Z1598⟩,⟨Z2438,Z7667,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z347 4),Z3713,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1088,(R (R Z5817 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z1815 u100 100),Z6944,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2707⟩,⟨⟨(R u4 Z551 4),Z3886,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1277 121),Z6094,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2018,Z7196,Z2018,Z2018⟩,(R u64 Z2879 64)⟩,⟨⟨Z706,(R (R Z5005 u48 48) u112 112),Z706,Z706⟩,⟨(R u32 Z1412 32),Z6430,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2215,Z7411,Z2215,Z2215⟩,(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z730,Z5101,Z730,Z730⟩,⟨Z1473,Z6526,Z1473,Z1473⟩,⟨(R Z2265 u48 48),Z7461,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3574,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z940 u23 23),(R (R Z5570 u48 48) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6791,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7801,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3763,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1125,(R (R Z5852 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u117 Z1905 117),Z7048,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2741 117)⟩,⟨⟨Z599,(R (R Z4596 u48 48) u112 112),Z599,Z599⟩,⟨Z1326,Z6202,Z1326,Z1326⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7251,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3388,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z747,Z5192,Z747,Z747⟩,⟨(R u32 Z1515 32),Z6578,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2319 u46 46),Z7536,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u78 Z256 78),Z3625,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u4 Z987 4),(R (R Z5710 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,Z6872,Z1734,Z1734⟩,Z2622⟩,⟨⟨(R Z466 u14 14),Z3801,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1175 87),Z5978,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u110 Z1961 110),Z7108,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u78 Z634 78),(R (R Z4666 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1362,Z6298,Z1362,Z1362⟩,⟨(R u121 Z2123 121),Z7301,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3052⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z786 78),(R (R Z5402 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1559 32),Z6702,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2401,Z7645,Z2401,Z2401⟩⟩,⟨⟨(R u87 Z317 87),Z3677,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1056 117),(R (R Z5773 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,Z6921,Z1782,Z1782⟩,Z2669⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,⟨(R (R Z1234 u96 96) u120 120),Z6046,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1998,Z7179,Z1998,Z1998⟩,(R u53 Z2820 53)⟩,⟨⟨(R u78 Z689 78),Z4920,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1391 u123 123),Z6370,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2177,Z7364,Z2177,Z2177⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3495,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z887,Z5496,Z887,Z887⟩,⟨(R u32 Z1608 32),Z6757,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2443,Z7676,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z361 68),Z3725,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1098,(R (R Z5822 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u4 Z1827 4),Z6971,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z2717 u100 100) u120 120)⟩,⟨⟨(R u4 Z560 4),Z4186,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1288,Z6122,Z1288,Z1288⟩,⟨Z2023,Z7203,Z2023,Z2023⟩,(R u57 Z2917 57)⟩,⟨⟨Z710,Z5023,Z710,Z710⟩,⟨Z1429,Z6453,Z1429,Z1429⟩,⟨Z2220,Z7425,Z2220,Z2220⟩,(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z735,Z5136,Z735,Z735⟩,⟨Z1497,Z6537,Z1497,Z1497⟩,⟨Z2271,Z7476,Z2271,Z2271⟩⟩,⟨⟨(R u65 Z212 65),Z3585,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z954 87),Z5586,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u1 Z1663 1),Z6819,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2581⟩,⟨⟨(R u65 Z427 65),Z3782,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1157 87),Z5861,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1913 117),Z7057,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z620 u14 14),Z4619,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1338 u122 122),Z6226,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7266,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z751,Z5339,Z751,Z751⟩,⟨Z1533,Z6602,Z1533,Z1533⟩,⟨(R u110 Z2323 110),Z7576,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u78 Z274 78),Z3635,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u68 Z1002 68),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1738,Z6899,Z1738,Z1738⟩,Z2639⟩,⟨⟨(R u78 Z479 78),Z3823,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1179 87),Z5990,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u110 Z1965 110),Z7113,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u117 Z2784 117)⟩,⟨⟨Z640,(R (R Z4671 u48 48) u112 112),Z640,Z640⟩,⟨Z1368,Z6309,Z1368,Z1368⟩,⟨Z2140,Z7332,Z2140,Z2140⟩,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z840 65),Z5416,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1572,Z6719,Z1572,Z1572⟩,⟨Z2415,Z7650,Z2415,Z2415⟩⟩,⟨⟨Z329,Z3688,Z329,Z329⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1790,Z6929,Z1790,Z1790⟩,Z2680⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,⟨(R u57 Z1244 57),Z6058,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2007,Z7188,Z2007,Z2007⟩,(R u117 Z2846 117)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4951,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1395 32),Z6394,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2191,Z7385,Z2191,Z2191⟩,(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z901,Z5508,Z901,Z901⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6765,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2447,Z7695,Z2447,Z2447⟩⟩,⟨⟨(R u68 Z371 68),Z3730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1108,(R (R Z5840 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u4 Z1834 4),Z6976,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u4 Z566 4),Z4312,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1300,Z6130,Z1300,Z1300⟩,⟨Z2027,Z7227,Z2027,Z2027⟩,(R u57 Z2922 57)⟩,⟨⟨Z714,(R (R Z5039 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1441 u96 96),Z6462,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2228,Z7429,Z2228,Z2228⟩,(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z719,Z5046,Z719,Z719⟩,⟨(R Z1446 u96 96),Z6486,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2239 u123 123),Z7438,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u68 Z169 68),Z3531,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z914,(R (R Z5544 u48 48) u112 112),Z914,Z914⟩,⟨(R u32 Z1618 32),Z6773,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2452 u112 112),Z7721,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3738,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1117,(R (R Z5845 u48 48) u112 112),Z1117,Z1117⟩,⟨(R u53 Z1877 53),Z6995,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u68 Z583 68),Z4478,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1313,Z6164,Z1313,Z1313⟩,⟨Z2034,Z7232,Z2034,Z2034⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z740,(R (R Z5172 u48 48) u112 112),Z740,Z740⟩,⟨(R u32 Z1502 32),Z6546,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7502,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨Z225,Z3594,Z225,Z225⟩,⟨(R u4 Z973 4),Z5685,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z6827,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2602⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,⟨(R u87 Z1164 87),Z5914,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1937,Z7074,Z1937,Z1937⟩,(R u117 Z2752 117)⟩,⟨⟨(R u78 Z626 78),(R (R Z4653 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1346,Z6253,Z1346,Z1346⟩,⟨(R u57 Z2100 57),Z7290,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z756,Z5376,Z756,Z756⟩,⟨(R u78 Z1545 78),Z6630,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z7634,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩⟩,⟨⟨(R Z302 u23 23),Z3644,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u68 Z1012 68),(R Z5749 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1761 u100 100),Z6909,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2660 u123 123)⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,⟨(R u32 Z1196 32),Z6010,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1973,Z7131,Z1973,Z1973⟩,(R u117 Z2789 117)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4707,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1375,Z6342,Z1375,Z1375⟩,⟨(R u110 Z2163 110),Z7337,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3475,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u65 Z854 65),(R (R Z5466 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1595,Z6737,Z1595,Z1595⟩,⟨Z2420,Z7661,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z341 4),Z3707,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1082,Z5804,Z1082,Z1082⟩,⟨Z1808,Z6938,Z1808,Z1808⟩,Z2694⟩,⟨⟨Z545,Z3883,Z545,Z545⟩,⟨(R u121 Z1271 121),Z6078,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2012,Z7193,Z2012,Z2012⟩,(R u64 Z2876 64)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4978,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1405 32),Z6418,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2207,Z7400,Z2207,Z2207⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z723,(R Z5084 u120 120),Z723,Z723⟩,⟨Z1470,Z6502,Z1470,Z1470⟩,⟨Z2244,Z7451,Z2244,Z2244⟩⟩,⟨⟨(R u1 Z176 1),Z3568,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z919,(R (R Z5567 u48 48) u112 112),Z919,Z919⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6782,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7779,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3753,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1121,Z1121⟩,⟨(R u53 Z1891 53),Z7038,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u68 Z590 68),(R (R Z4562 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1319,Z6193,Z1319,Z1319⟩,⟨(R Z2055 u48 48),Z7242,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z744,(R (R Z5177 u48 48) u112 112),Z744,Z744⟩,⟨Z1509,Z6561,Z1509,Z1509⟩,⟨Z2295,Z7516,Z2295,Z2295⟩⟩,⟨⟨Z251,Z3615,Z251,Z251⟩,⟨(R u4 Z982 4),(R (R Z5691 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1720,Z6842,Z1720,Z1720⟩,(R Z2610 u122 122)⟩,⟨⟨(R Z462 u14 14),Z3797,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1169 87),Z5966,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1954,Z7089,Z1954,Z1954⟩,(R u53 Z2757 53)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1351,Z6284,Z1351,Z1351⟩,⟨(R u121 Z2117 121),Z7296,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z766 32),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1554 32),Z6665,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u110 (R u78 Z2393 78) 110),Z7641,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩⟩,⟨⟨(R u87 Z310 87),Z3651,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u53 Z1030 53),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1765,Z6917,Z1765,Z1765⟩,Z2666⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,⟨(R Z1205 u23 23),Z6034,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1985,Z7173,Z1985,Z1985⟩,(R u53 Z2809 53)⟩,⟨⟨(R u78 Z686 78),Z4907,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1384,Z6361,Z1384,Z1384⟩,⟨Z2171,Z7347,Z2171,Z2171⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3489,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z879,(R (R Z5492 u48 48) u112 112),Z879,Z879⟩,⟨(R u87 Z1599 87),Z6749,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2439,Z7670,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z351 4),Z3719,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1090,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1090,Z1090⟩,⟨Z1817,Z6947,Z1817,Z1817⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R Z4094 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),Z6106,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2020,Z7197,Z2020,Z2020⟩,Z2882⟩,⟨⟨Z707,Z5007,Z707,Z707⟩,⟨Z1418,Z6438,Z1418,Z1418⟩,⟨Z2216,Z7417,Z2216,Z2216⟩,(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z732,(R (R Z5108 u48 48) u112 112),Z732,Z732⟩,⟨Z1476,Z6528,Z1476,Z1476⟩,⟨Z2266,Z7466,Z2266,Z2266⟩⟩,⟨⟨(R u65 Z206 65),Z3575,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z941,(R (R Z5571 u48 48) u112 112),Z941,Z941⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6796,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7806,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3775,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1126,Z5854,Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z7051,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2742 117)⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨Z1328,Z6203,Z1328,Z1328⟩,⟨(R (R Z2078 u100 100) u112 112),Z7259,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z748,(R (R Z5320 u48 48) u112 112),Z748,Z748⟩,⟨Z1518,Z6590,Z1518,Z1518⟩,⟨(R Z2320 u46 46),Z7555,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u78 Z262 78),Z3629,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u4 Z989 4),(R (R Z5718 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,Z6884,Z1735,Z1735⟩,Z2623⟩,⟨⟨(R u78 Z472 78),Z3803,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1176 87),Z5982,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1962,Z7110,Z1962,Z1962⟩,(R u53 Z2761 53)⟩,⟨⟨Z637,(R (R Z4667 u48 48) u112 112),Z637,Z637⟩,⟨Z1363,Z6302,Z1363,Z1363⟩,⟨(R u121 Z2125 121),Z7304,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3061⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),Z5407,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1563 32),Z6714,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2412,Z7646,Z2412,Z2412⟩⟩,⟨⟨(R u87 Z321 87),Z3682,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1058 117),(R (R Z5789 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,Z6923,Z1787,Z1787⟩,Z2671⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨Z1235,Z6050,Z1235,Z1235⟩,⟨Z2001,Z7182,Z2001,Z2001⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z690 78),Z4938,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1392 u123 123),Z6374,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u110 Z2180 110),Z7367,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3496,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z888,Z5500,Z888,Z888⟩,⟨(R u32 Z1609 32),Z6758,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2444,Z7685,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z365 68),Z3726,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1101,Z5823,Z1101,Z1101⟩,⟨(R u4 Z1828 4),Z6972,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z2718 u100 100) u120 120)⟩,⟨⟨(R u4 Z561 4),Z4188,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1291,Z6124,Z1291,Z1291⟩,⟨Z2024,Z7209,Z2024,Z2024⟩,(R u57 Z2918 57)⟩,⟨⟨Z711,(R (R Z5029 u48 48) u112 112),Z711,Z711⟩,⟨Z1430,Z6454,Z1430,Z1430⟩,⟨Z2222,Z7426,Z2222,Z2222⟩,(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z736,Z5137,Z736,Z736⟩,⟨Z1498,Z6538,Z1498,Z1498⟩,⟨Z2272,Z7477,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z213 65),Z3586,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z956 87),(R (R Z5656 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1680,Z6821,Z1680,Z1680⟩,Z2582⟩,⟨⟨(R u65 Z428 65),Z3783,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1158 87),(R Z5865 u120 120),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1914 117),Z7062,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2747 117)⟩,⟨⟨(R Z621 u14 14),(R (R Z4622 u48 48) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1339 u122 122),Z6234,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2086 57),Z7272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z752,(R (R Z5356 u48 48) u112 112),Z752,Z752⟩,⟨(R u78 Z1534 78),Z6606,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u110 Z2325 110),Z7586,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨(R u68 Z1004 68),(R (R Z5735 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1744,Z6901,Z1744,Z1744⟩,Z2645⟩,⟨⟨(R u78 Z485 78),Z3827,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u87 Z1180 87),Z5994,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1966,Z7115,Z1966,Z1966⟩,(R u117 Z2785 117)⟩,⟨⟨Z651,(R (R Z4672 u48 48) u112 112),Z651,Z651⟩,⟨Z1369,Z6310,Z1369,Z1369⟩,⟨Z2151,Z7333,Z2151,Z2151⟩,Z3072⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3470,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u65 Z843 65),Z5417,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1590 87),Z6721,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2416,Z7653,Z2416,Z2416⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨(R u117 Z1067 117),(R (R Z5799 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,Z6930,Z1791,Z1791⟩,Z2689⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,⟨(R u57 Z1248 57),Z6061,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,Z7189,Z2008,Z2008⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4960,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1396,Z6406,Z1396,Z1396⟩,⟨Z2194,Z7386,Z2194,Z2194⟩,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3505,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z903,(R (R Z5525 u48 48) u112 112),Z903,Z903⟩,⟨(R u32 Z1614 32),Z6766,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2448 u112 112),Z7699,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1113,(R (R Z5841 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z6977,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u68 Z574 68),(R (R Z4342 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1302,Z6138,Z1302,Z1302⟩,⟨Z2028,Z7228,Z2028,Z2028⟩,(R u57 Z2926 57)⟩,⟨⟨Z715,(R (R Z5040 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1442 u96 96),Z6468,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2230,Z7431,Z2230,Z2230⟩,(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z720,(R Z5053 u120 120),Z720,Z720⟩,⟨Z1447,Z6493,Z1447,Z1447⟩,⟨(R Z2240 u123 123),Z7441,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u68 Z171 68),Z3550,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z915,(R (R Z5552 u48 48) u112 112),Z915,Z915⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6779,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7738,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z384,Z3739,Z384,Z384⟩,⟨Z1118,(R (R Z5846 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u53 Z1879 53),Z7003,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u68 Z586 68),Z4509,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1315,Z6170,Z1315,Z1315⟩,⟨Z2036,Z7233,Z2036,Z2036⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3376,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z741,(R (R (R Z5174 u48 48) u112 112) u120 120),Z741,Z741⟩,⟨(R u32 Z1504 32),Z6549,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2292 u100 100),Z7505,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨Z228,Z3595,Z228,Z228⟩,⟨(R u4 Z976 4),(R (R Z5687 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),Z6832,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2605⟩,⟨⟨Z450,Z3793,Z450,Z450⟩,⟨(R u87 Z1165 87),Z5954,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z1945 u46 46),Z7076,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2753⟩,⟨⟨(R u78 Z627 78),(R (R Z4656 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1347,Z6262,Z1347,Z1347⟩,⟨(R u57 Z2102 57),Z7293,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z757,(R (R Z5383 u48 48) u112 112),Z757,Z757⟩,⟨(R u78 Z1546 78),Z6642,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7635,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩⟩,⟨⟨Z303,Z3645,Z303,Z303⟩,⟨(R u68 Z1013 68),(R (R Z5754 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1762 u100 100),Z6911,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2661 u123 123)⟩,⟨⟨Z514,Z3839,Z514,Z514⟩,⟨(R u32 Z1197 32),Z6018,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,Z7142,Z1977,Z1977⟩,(R Z2805 u120 120)⟩,⟨⟨(R u78 Z683 78),Z4730,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1378,Z6350,Z1378,Z1378⟩,⟨Z2164,Z7338,Z2164,Z2164⟩,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3477,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z859,(R (R Z5481 u48 48) u112 112),Z859,Z859⟩,⟨(R u87 Z1596 87),Z6740,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2421,Z7662,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z345 4),Z3710,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1084,(R Z5813 u120 120),Z1084,Z1084⟩,⟨(R Z1813 u100 100),Z6940,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2696⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨(R u121 Z1274 121),Z6082,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2013,Z7194,Z2013,Z2013⟩,(R u64 Z2877 64)⟩,⟨⟨(R u78 Z699 78),(R (R Z4995 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1407 32),Z6422,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2210,Z7405,Z2210,Z2210⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z724,Z5086,Z724,Z724⟩,⟨Z1471,Z6510,Z1471,Z1471⟩,⟨Z2246,Z7455,Z2246,Z2246⟩⟩,⟨⟨(R u1 Z180 1),Z3570,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z926,(R (R (R Z5568 u48 48) u112 112) u120 120),Z926,Z926⟩,⟨(R u32 Z1623 32),Z6785,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7784,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3754,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,(R (R Z5850 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z7041,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u68 Z592 68),(R (R Z4564 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1322,Z6194,Z1322,Z1322⟩,⟨(R Z2056 u48 48),Z7246,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z745,(R Z5189 u120 120),Z745,Z745⟩,⟨(R u32 Z1511 32),Z6562,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2316 u46 46),Z7523,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R Z253 u14 14),Z3619,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u4 Z984 4),(R (R Z5692 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1723,Z6853,Z1723,Z1723⟩,(R Z2611 u122 122)⟩,⟨⟨Z464,Z3799,Z464,Z464⟩,⟨(R u87 Z1172 87),Z5970,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u110 Z1955 110),Z7093,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1358,Z6286,Z1358,Z1358⟩,⟨(R u121 Z2119 121),Z7298,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z5400 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u32 Z1556 32),Z6666,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7643,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩⟩,⟨⟨(R u87 Z315 87),Z3674,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u53 Z1032 53),(R (R Z5771 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,Z6919,Z1770,Z1770⟩,Z2667⟩,⟨⟨Z520,Z3856,Z520,Z520⟩,⟨(R u87 Z1209 87),Z6038,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1986,Z7174,Z1986,Z1986⟩,(R u53 Z2817 53)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4914 u48 48) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1389 u123 123),Z6362,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u110 Z2173 110),Z7351,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3491,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z882,(R (R Z5493 u48 48) u112 112),Z882,Z882⟩,⟨(R Z1602 u96 96),Z6752,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2440,Z7671,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z352 4),Z3721,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1093,(R (R Z5820 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u4 Z1822 4),Z6949,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2715 u100 100) u120 120)⟩,⟨⟨(R u4 Z555 4),(R (R Z4096 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),Z6114,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2021,Z7199,Z2021,Z2021⟩,(R u57 Z2914 57)⟩,⟨⟨Z708,(R (R Z5014 u48 48) u112 112),Z708,Z708⟩,⟨Z1423,Z6442,Z1423,Z1423⟩,⟨Z2217,Z7423,Z2217,Z2217⟩,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z733,Z5114,Z733,Z733⟩,⟨Z1485,Z6533,Z1485,Z1485⟩,⟨(R Z2267 u48 48),Z7472,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3579,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z942 u23 23),Z5572,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u32 Z1627 32),Z6800,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2560,Z7821,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1127,Z5856,Z1127,Z1127⟩,⟨(R u117 Z1909 117),Z7053,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2743 117)⟩,⟨⟨Z618,Z4609,Z618,Z618⟩,⟨(R Z1336 u122 122),Z6206,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7262,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z749,Z5322,Z749,Z749⟩,⟨Z1531,Z6592,Z1531,Z1531⟩,⟨Z2321,Z7567,Z2321,Z2321⟩⟩,⟨⟨(R u78 Z268 78),Z3632,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u4 Z990 4),Z5719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,Z6886,Z1736,Z1736⟩,Z2634⟩,⟨⟨(R u78 Z473 78),Z3805,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u87 Z1177 87),Z5986,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1963,Z7111,Z1963,Z1963⟩,(R u53 Z2762 53)⟩,⟨⟨Z638,(R (R Z4668 u48 48) u112 112),Z638,Z638⟩,⟨Z1364,Z6304,Z1364,Z1364⟩,⟨Z2131,Z7305,Z2131,Z2131⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3462,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u1 Z814 1),Z5411,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,Z6716,Z1565,Z1565⟩,⟨Z2413,Z7647,Z2413,Z2413⟩⟩,⟨⟨(R u87 Z323 87),Z3683,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5792 u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1788,Z6924,Z1788,Z1788⟩,Z2673⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,⟨(R u57 Z1239 57),Z6054,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,Z7185,Z2004,Z2004⟩,(R u117 Z2844 117)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4945 u48 48) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1393 u123 123),Z6378,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2186 u122 122),Z7375,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z895,(R Z5505 u120 120),Z895,Z895⟩,⟨(R u32 Z1611 32),Z6762,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2445,Z7690,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z366 68),Z3727,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1104,(R Z5834 u120 120),Z1104,Z1104⟩,⟨(R u4 Z1831 4),Z6974,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u4 Z563 4),Z4254,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1294,Z6126,Z1294,Z1294⟩,⟨Z2025,Z7215,Z2025,Z2025⟩,(R u57 Z2920 57)⟩,⟨⟨Z712,(R (R Z5036 u48 48) u112 112),Z712,Z712⟩,⟨Z1435,Z6455,Z1435,Z1435⟩,⟨Z2224,Z7427,Z2224,Z2224⟩,(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z737,Z5147,Z737,Z737⟩,⟨Z1499,Z6541,Z1499,Z1499⟩,⟨Z2278,Z7486,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z214 65),Z3589,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z961 87),(R (R Z5665 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1689 65),Z6822,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2585⟩,⟨⟨(R u65 Z430 65),Z3784,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1160 87),Z5867,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1917 117),Z7066,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z622 u14 14),(R (R Z4624 u48 48) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1340 u122 122),Z6238,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2089 57),Z7278,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z753,Z5361,Z753,Z753⟩,⟨(R u78 Z1536 78),Z6610,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2334,Z7595,Z2334,Z2334⟩⟩,⟨⟨Z281,Z3639,Z281,Z281⟩,⟨(R u68 Z1006 68),(R (R Z5736 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1746,Z6902,Z1746,Z1746⟩,Z2646⟩,⟨⟨Z490,Z3830,Z490,Z490⟩,⟨(R u87 Z1181 87),Z5998,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u110 Z1967 110),Z7116,(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 Z679 78),Z4674,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1370,Z6318,Z1370,Z1370⟩,⟨Z2152,Z7334,Z2152,Z2152⟩,Z3098⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3471,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u65 Z845 65),(R (R Z5424 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1592,Z6733,Z1592,Z1592⟩,⟨Z2417,Z7654,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z335 4),Z3691,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),(R (R Z5800 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1802,Z6932,Z1802,Z1802⟩,Z2690⟩,⟨⟨Z541,Z3878,Z541,Z541⟩,⟨(R u121 Z1265 121),Z6066,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2009,Z7190,Z2009,Z2009⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u78 Z695 78),Z4965,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1398,Z6409,Z1398,Z1398⟩,⟨Z2195,Z7395,Z2195,Z2195⟩,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3506,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z908,Z5530,Z908,Z908⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6767,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R Z2449 u112 112),Z7702,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3733,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1114,(R (R Z5842 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z6980,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2727 53)⟩,⟨⟨(R u68 Z577 68),Z4367,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1305,Z6142,Z1305,Z1305⟩,⟨Z2029,Z7229,Z2029,Z2029⟩,(R u57 Z2927 57)⟩,⟨⟨Z716,(R (R Z5041 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1443 u96 96),Z6470,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2233,Z7432,Z2233,Z2233⟩,(R u64 (R u32 Z3279 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z721,Z5076,Z721,Z721⟩,⟨Z1450,Z6494,Z1450,Z1450⟩,⟨(R Z2241 u123 123),Z7442,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3563,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z916,(R (R Z5559 u48 48) u112 112),Z916,Z916⟩,⟨(R u32 Z1620 32),Z6780,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7757,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z387,Z3741,Z387,Z387⟩,⟨Z1119,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1119,Z1119⟩,⟨(R u53 Z1885 53),Z7006,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u68 Z587 68),Z4511,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1316,Z6174,Z1316,Z1316⟩,⟨Z2042,Z7235,Z2042,Z2042⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z742,(R (R Z5175 u48 48) u112 112),Z742,Z742⟩,⟨Z1505,Z6557,Z1505,Z1505⟩,⟨(R (R Z2293 u100 100) u112 112),Z7506,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3596,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z978 4),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z6833,Z1706,Z1706⟩,(R Z2607 u122 122)⟩,⟨⟨Z456,Z3794,Z456,Z456⟩,⟨(R u87 Z1166 87),Z5958,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z1949 u46 46),Z7080,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1348,Z6266,Z1348,Z1348⟩,⟨(R u121 Z2112 121),Z7294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z758,(R (R Z5390 u48 48) u112 112),Z758,Z758⟩,⟨(R Z1548 u96 96),Z6646,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 Z2391 110),Z7637,(R u110 Z2391 110),(R u110 Z2391 110)⟩⟩,⟨⟨(R Z304 u23 23),Z3647,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u68 Z1015 68),(R (R Z5761 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1763,Z6914,Z1763,Z1763⟩,(R Z2663 u123 123)⟩,⟨⟨Z515,Z3840,Z515,Z515⟩,⟨Z1198,Z6022,Z1198,Z1198⟩,⟨Z1982,Z7143,Z1982,Z1982⟩,Z2806⟩,⟨⟨(R u78 Z684 78),Z4732,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1379,Z6354,Z1379,Z1379⟩,⟨Z2166,Z7340,Z2166,Z2166⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3481,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z864,(R (R (R Z5490 u48 48) u112 112) u120 120),Z864,Z864⟩,⟨(R u87 Z1597 87),Z6746,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2426 u48 48),Z7665,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3712,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1087,Z5815,Z1087,Z1087⟩,⟨(R Z1814 u100 100),Z6943,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2701⟩,⟨⟨(R u4 Z548 4),Z3885,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1276 121),Z6090,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2014,Z7195,Z2014,Z2014⟩,Z2878⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1409,Z6426,Z1409,Z1409⟩,⟨Z2212,Z7409,Z2212,Z2212⟩,(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z728,Z5087,Z728,Z728⟩,⟨Z1472,Z6514,Z1472,Z1472⟩,⟨(R Z2264 u48 48),Z7458,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3572,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z938 u23 23),(R (R Z5569 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6787,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7788,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3756,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,(R (R Z5851 u48 48) u112 112),Z1124,Z1124⟩,⟨(R u117 Z1903 117),Z7042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2740 117)⟩,⟨⟨Z595,(R (R Z4594 u48 48) u112 112),Z595,Z595⟩,⟨Z1325,Z6198,Z1325,Z1325⟩,⟨Z2060,Z7249,Z2060,Z2060⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z746,Z5191,Z746,Z746⟩,⟨(R u32 Z1513 32),Z6570,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2318 u46 46),Z7525,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R Z254 u14 14),Z3620,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u4 Z986 4),Z5706,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,Z6861,Z1729,Z1729⟩,Z2613⟩,⟨⟨(R Z465 u14 14),Z3800,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1174 87),Z5974,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1957,Z7107,Z1957,Z1957⟩,(R u53 Z2759 53)⟩,⟨⟨(R u78 Z633 78),(R (R Z4665 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1359,Z6294,Z1359,Z1359⟩,⟨(R u121 Z2121 121),Z7299,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3024⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z785 78),(R (R Z5401 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1557 32),Z6682,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u110 Z2395 110) u112 112),Z7644,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩⟩,⟨⟨Z316,Z3675,Z316,Z316⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5772 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1773,Z6920,Z1773,Z1773⟩,Z2668⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,⟨(R u87 Z1211 87),Z6042,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1995,Z7176,Z1995,Z1995⟩,(R u53 Z2818 53)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4919,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1390 u123 123),Z6366,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u110 Z2175 110),Z7356,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3493,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z885,Z5494,Z885,Z885⟩,⟨(R u32 Z1607 32),Z6756,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2441,Z7675,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z353 4),Z3722,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1095,(R (R Z5821 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u4 Z1825 4),Z6964,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2716 u100 100)⟩,⟨⟨(R u4 Z557 4),(R (R Z4162 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1282,Z6118,Z1282,Z1282⟩,⟨Z2022,Z7200,Z2022,Z2022⟩,(R u57 Z2916 57)⟩,⟨⟨Z709,(R (R Z5022 u48 48) u112 112),Z709,Z709⟩,⟨Z1424,Z6450,Z1424,Z1424⟩,⟨Z2219,Z7424,Z2219,Z2219⟩,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z734,(R (R Z5131 u48 48) u112 112),Z734,Z734⟩,⟨Z1495,Z6534,Z1495,Z1495⟩,⟨(R Z2268 u48 48),Z7474,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3581,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z943 u23 23),(R Z5583 u120 120),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1659,Z6818,Z1659,Z1659⟩,⟨Z2576,Z7840,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1128,(R Z5859 u120 120),Z1128,Z1128⟩,⟨(R u117 Z1911 117),Z7056,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2744 117)⟩,⟨⟨Z619,Z4614,Z619,Z619⟩,⟨(R Z1337 u122 122),Z6222,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7265,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z750,(R (R Z5333 u48 48) u112 112),Z750,Z750⟩,⟨(R u78 Z1532 78),Z6594,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 Z2322 110),Z7568,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨(R u68 Z999 68),(R (R Z5725 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1737,Z6889,Z1737,Z1737⟩,Z2636⟩,⟨⟨Z476,Z3806,Z476,Z476⟩,⟨(R u87 Z1178 87),Z5989,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u110 Z1964 110),Z7112,(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u53 Z2763 53)⟩,⟨⟨Z639,(R (R Z4670 u48 48) u112 112),Z639,Z639⟩,⟨Z1367,Z6306,Z1367,Z1367⟩,⟨Z2136,Z7308,Z2136,Z2136⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3467,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z833,(R Z5414 u120 120),Z833,Z833⟩,⟨Z1566,Z6717,Z1566,Z1566⟩,⟨Z2414,Z7649,Z2414,Z2414⟩⟩,⟨⟨(R u87 Z327 87),Z3684,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5796 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1789,Z6926,Z1789,Z1789⟩,Z2677⟩,⟨⟨Z535,Z3875,Z535,Z535⟩,⟨(R u57 Z1242 57),Z6056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,Z7186,Z2005,Z2005⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u78 Z692 78),Z4950,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1394,Z6390,Z1394,Z1394⟩,⟨Z2189,Z7383,Z2189,Z2189⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z899,Z5507,Z899,Z899⟩,⟨(R u32 Z1612 32),Z6764,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2446,Z7691,Z2446,Z2446⟩⟩,⟨⟨(R u68 Z367 68),Z3729,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1107,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1107,Z1107⟩,⟨(R u4 Z1833 4),Z6975,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u4 Z564 4),Z4310,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1299,Z6129,Z1299,Z1299⟩,⟨Z2026,Z7220,Z2026,Z2026⟩,(R u57 Z2921 57)⟩,⟨⟨Z713,(R (R (R Z5038 u48 48) u112 112) u120 120),Z713,Z713⟩,⟨Z1436,Z6456,Z1436,Z1436⟩,⟨Z2226,Z7428,Z2226,Z2226⟩,(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z738,(R (R Z5150 u48 48) u112 112),Z738,Z738⟩,⟨Z1500,Z6542,Z1500,Z1500⟩,⟨Z2284,Z7490,Z2284,Z2284⟩⟩,⟨⟨(R u65 Z218 65),Z3591,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z967,(R (R Z5673 u48 48) u112 112),Z967,Z967⟩,⟨(R u65 Z1692 65),Z6823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2598⟩,⟨⟨(R u65 Z431 65),Z3786,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1161 87),(R Z5871 u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1919,Z7070,Z1919,Z1919⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z623 u14 14),(R (R Z4650 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1341,Z6242,Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z7280,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z754,(R (R Z5366 u48 48) u112 112),Z754,Z754⟩,⟨(R u78 Z1543 78),Z6618,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2347,Z7602,Z2347,Z2347⟩⟩,⟨⟨Z290,Z3641,Z290,Z290⟩,⟨(R u68 Z1008 68),(R (R Z5737 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,Z2649⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,⟨Z1182,Z6002,Z1182,Z1182⟩,⟨(R u110 Z1968 110),Z7122,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u78 Z680 78),Z4676,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1372,Z6322,Z1372,Z1372⟩,⟨(R Z2157 u46 46),Z7335,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3472,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u65 Z849 65),(R (R Z5447 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u87 Z1593 87),Z6734,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2418,Z7657,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z339 4),Z3692,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1076,(R (R Z5801 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1803,Z6934,Z1803,Z1803⟩,Z2691⟩,⟨⟨Z543,Z3881,Z543,Z543⟩,⟨(R u121 Z1268 121),Z6070,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2010,Z7191,Z2010,Z2010⟩,Z2865⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4972 u48 48) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1399 32),Z6410,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2196,Z7398,Z2196,Z2196⟩,Z3211⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3527,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z911,Z5531,Z911,Z911⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6768,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2450 u112 112),Z7703,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z377 68),Z3735,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1115,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z6986,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z580 68),(R (R Z4394 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1310,Z6158,Z1310,Z1310⟩,⟨Z2030,Z7230,Z2030,Z2030⟩,(R u57 Z2928 57)⟩,⟨⟨Z717,Z5042,Z717,Z717⟩,⟨Z1444,Z6472,Z1444,Z1444⟩,⟨(R Z2236 u123 123),Z7434,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30138 ok30138)
