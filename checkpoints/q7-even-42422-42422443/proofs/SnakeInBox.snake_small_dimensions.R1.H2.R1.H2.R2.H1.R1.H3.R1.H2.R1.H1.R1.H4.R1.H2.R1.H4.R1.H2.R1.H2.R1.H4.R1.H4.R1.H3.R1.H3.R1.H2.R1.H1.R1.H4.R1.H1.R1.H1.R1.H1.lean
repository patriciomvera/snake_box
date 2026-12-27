import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37576 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326229) (lf 8560226086891635212320) (lf 90119)) (node (lf 122608365592731) (lf 17046741118) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029098) (lf 126458467762266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 1044959922079203408) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646737) (lf 3375437) (lf 140752387964976) (lf 1646737)) (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649892996) (lf 1135033558256894030) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389533805) (lf 972858892902105102) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 1080958476085887020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 1022424877082640398) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 10404224882845061103626) (lf 837768495663366196) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 936838889090973732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 122060287426582) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204359) (lf 3178789) (lf 6936804524210208047140) (lf 1204359)) (node (lf 10805829785) (lf 119855693643854) (lf 10805829785) (lf 10805829785)) (node (lf 139100906021045) (lf 131956831289446) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755017) (lf 7674485122781442850828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 3424597) (lf 8560145037491505184828) (lf 10403045515)) (node (lf 11745468587) (lf 918821190637289502) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 131949449314388) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 7231817309306648477710) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 11677925422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 1022420479438716948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 972880883537641492) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 918836587491065914) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759956) (lf 102261024522298) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569931) (lf 140754334040102) (lf 14698569931) (lf 14698569931)) (node (lf 2089087) (lf 972878684917006362) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3244337) (lf 140751985213476) (lf 1220741)) (node (lf 125905692565667) (lf 1026938371710943318) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 981896874993287244) (lf 12819325087) (lf 12819325087)) (node (lf 1080992019110232232) (lf 7674566187574735667212) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758734477) (lf 3408225) (lf 972886384317087812) (lf 13758734477)) (node (lf 33538393350157) (lf 95669054717996) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 1135033558256894048) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 7674593210272011567118) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 86870478979102) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526737) (lf 9297996781644673400884) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 124809066496022) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7231817313704694988822) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319053) (lf 1089620) (lf 1319053) (lf 1319053)) (node (lf 16577454247) (lf 13691191372) (lf 16577454247) (lf 16577454247)) (node (lf 139652943790238) (lf 1022431476971077688) (lf 139652943790238) (lf 139652943790238)) (node (lf 17249059068) (lf 140752387784730) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 335889) (lf 3522875) (lf 8560118009296671146032) (lf 335889)) (node (lf 11745419427) (lf 1135032459349426276) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 117653516222542) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 7010609501709550452748) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3359083) (lf 140751985573968) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 11543707692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1022424876948422668) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 972886380693209102) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 1080958477495304236) (lf 3825475609) (lf 3825475609)) (node (lf 12550840499) (lf 1135006070466002996) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1022418281220735008) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 972874286601994262) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696838159) (lf 15301910628) (lf 34636696838159) (lf 34636696838159)) (node (lf 1531963) (lf 15301640276) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 138003609010238) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178765) (lf 972878685319659552) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 1044957170078908448) (lf 155659)) (node (lf 122608365592719) (lf 112159246417996) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227823600260169882) (lf 139652607492186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 140754334384208) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3490125) (lf 1153024871048380472) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 112160789856286) (lf 11879653541) (lf 11879653541)) (node (lf 47834057990211) (lf 138546787582030) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315693645) (lf 5903633721598635327502) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015240155307) (lf 102266258800686) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551566) (lf 118756786069518) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947))) (node (node (lf 10404369013426299748362) (lf 12080701492) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 93091568025196665124454420) (lf 131953878499386) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564376728) (lf 124809469263908) (lf 14564376728) (lf 14564376728)) (node (lf 2072701) (lf 1153049058022850582) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1153022670682914852) (lf 1335435)) (node (lf 2617548835) (lf 126452897726542) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 16107110512) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3408215) (lf 8560226102284798001212) (lf 13624369291)) (node (lf 11745452195) (lf 86867056377886) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 1135024762163822678) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 95663149400110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757064) (lf 124809066479636) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023603) (lf 1153029266679037972) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 963872583764852794) (lf 10805797013) (lf 10805797013)) (node (lf 12819308723) (lf 9298140900131284402234) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956382669815962) (lf 936845486160740400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1720444884832075838) (lf 972881983451938842) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 122887) (lf 3473717) (lf 8560081975002093977638) (lf 122887)) (node (lf 125906229502117) (lf 1026940570734198874) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866527) (lf 981896877006602316) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007725) (lf 7231862344203410636812) (lf 1007725) (lf 1007725))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 140751985475652) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 8043591158634331406380) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 9298240003512342544486) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 999895883829346318) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 1026907585519583262) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833297) (lf 117659824472116) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 1022407285701640218) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 6051252714582900473878) (lf 7852564533) (lf 7852564533))) (node (node (lf 1548429) (lf 14362386518) (lf 1548429) (lf 1548429)) (node (lf 1107989974287270054) (lf 14362001486) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 23623114784) (lf 1022424880169648188) (lf 23623114784) (lf 23623114784)) (node (lf 3195139) (lf 999889287967440928) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3162431) (lf 999902483180912688) (lf 598057)) (node (lf 8486285992611741450374) (lf 1135033558256893959) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 138546787287118) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958115) (lf 7674701295563557027852) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3285391) (lf 127558248759400) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 918828888426643500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 124809469067276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347121) (lf 1153035863346249742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14563877015) (lf 11678031918) (lf 14563877015) (lf 14563877015)) (node (lf 1466531) (lf 1144013269855010868) (lf 1466531) (lf 1466531)) (node (lf 135804250415255) (lf 1022425977802244128) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1153022669743390742) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014166282395) (lf 15436128358) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064487963) (lf 16912449620) (lf 33539064487963) (lf 33539064487963)) (node (lf 107598678076771388835266596) (lf 124809066872900) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293453) (lf 999902482107170848) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 1153012775078117412) (lf 548883)) (node (lf 8191210140627843104910) (lf 1135019265209892940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 983136) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 17181728984) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885787659) (lf 3457359) (lf 1153035866164822072) (lf 2885787659)) (node (lf 15637815465) (lf 119857371365406) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 1135024762163740756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 7231799294908138962958) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 105015240155279) (lf 11677581358) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 140752723230734) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 1153011674492731412) (lf 811091) (lf 811091))) (node (node (lf 14698143899) (lf 981883683739484212) (lf 14698143899) (lf 14698143899)) (node (lf 99517816152213) (lf 918836583800078394) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1022420480646676518) (lf 1794139) (lf 1794139)) (node (lf 1711436586065690684) (lf 972865490777276442) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597603) (lf 3309863) (lf 1153024869706203172) (lf 1597603)) (node (lf 8338730055520019054755) (lf 117656804573268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 17046683768) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 132506789404901) (lf 1153002877862707212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 140752388063292) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 1080950779504345118) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 1026940569861783642) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 7231844330904412749838) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876947) (lf 125353386082309) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688749) (lf 963865983540953134) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422724240) (lf 1022401787874983958) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859763) (lf 1153035863748902932) (lf 1859763) (lf 1859763))) (node (node (lf 1269909) (lf 13691297868) (lf 1269909) (lf 1269909)) (node (lf 12819308695) (lf 13690847308) (lf 12819308695) (lf 12819308695)) (node (lf 16913219788) (lf 1044959919931719728) (lf 16913219788) (lf 16913219788)) (node (lf 141304358756543) (lf 972891879056736282) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1171591) (lf 3277113) (lf 1153024869840420902) (lf 1171591)) (node (lf 8412526040113556504708) (lf 1135026961791287386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551768223) (lf 8855464088253328293964) (lf 140200551768223) (lf 140200551768223)) (node (lf 1007727) (lf 1153011673955860492) (lf 1007727) (lf 1007727))) (node (node (lf 96216999387275) (lf 3457381) (lf 1153035867104346182) (lf 96216999387275)) (node (lf 103915728511141) (lf 11543363628) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 1022401787203895308) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 1153022669206519822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429708439) (lf 1134993976576671774) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328720) (lf 126455917625396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685190164) (lf 1022431474957811738) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443547829) (lf 7010483406417541988374) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 14630821978) (lf 18144022454287) (lf 18144022454287)) (node (lf 1107989973884518550) (lf 15435874382) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 843875) (lf 124809469460540) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 7231871362397781671968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3227973) (lf 1153025970023153712) (lf 1384583)) (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 117655797940302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 1153030365653811212) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3457393) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994347) (lf 981879282807193644) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758980293) (lf 1022399588314824718) (lf 13758980293) (lf 13758980293)) (node (lf 132506789224625) (lf 140752387686414) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416458905) (lf 981880382318559239) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 1026919679140855860) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1044959918857977888) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164280) (lf 972881983183503382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326807) (lf 16107044871) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 125358687682646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705543946405) (lf 124809066889286) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244303) (lf 1153025968949411872) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 972874287541518372) (lf 1204357)) (node (lf 53328528793617) (lf 9060384846) (lf 53328528793617) (lf 53328528793617)) (node (lf 11658900734477227950124) (lf 131956697071716) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 57731273498697) (lf 140753059471464) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3260753) (lf 140752388030520) (lf 9597722763)) (node (lf 3154485291) (lf 131951999451166) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 1080990361923141716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 1153003977508569102) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 105015105904783) (lf 11677728814) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 1022407285298987028) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 1153018271562596372) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 98964972961844) (lf 14698111115) (lf 14698111115)) (node (lf 134702591025317) (lf 102261024473146) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 1022431475763118118) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050861) (lf 1153012774407028762) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 172037) (lf 3408175) (lf 1153030367264423972) (lf 172037)) (node (lf 88255274378863047984037892) (lf 126452897726548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 112158239735884) (lf 69823216705567) (lf 69823216705567)) (node (lf 1080992019110461640) (lf 999883789067042828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988683) (lf 3490139) (lf 122060287754302) (lf 11610988683)) (node (lf 26941055131661) (lf 8043744273325080887326) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 9298239996915272777818) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1153009475066789902) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 10604290078) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 1135002771931267118) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1022420479572934678) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 140752387735572) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805747853) (lf 1089614) (lf 10805747853) (lf 10805747853)) (node (lf 16577405079) (lf 13690994764) (lf 16577405079) (lf 16577405079)) (node (lf 140202699579551) (lf 140754334122032) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099197104318) (lf 122060287459354) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 57349) (lf 3391803) (lf 122060287557670) (lf 57349)) (node (lf 10847144904496058220550) (lf 1035953267547095140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13356277955) (lf 9298194953222417596492) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 999895883695128588) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 3424615) (lf 140752388145222) (lf 783705509597364358)) (node (lf 130304812916909) (lf 11543511084) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 1022413881831981068) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363561) (lf 7674701296663068655630) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797335) (lf 918828890909671468) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 140754333941786) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121423) (lf 1089632) (lf 34636831121423) (lf 34636831121423)) (node (lf 1405154423310975000) (lf 17046683726) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 1022424880303865918) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 7674638256163890004000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3211591) (lf 999913478297354288) (lf 1384581)) (node (lf 7046766629) (lf 6862999530218191224862) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 8053850190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 1044953870201847820) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 1144008871808499756) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 1022408384407977998) (lf 15906480325) (lf 15906480325)) (node (lf 8892402629997261095088) (lf 972859992816402452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437673615379) (lf 1035923580867362862) (lf 32437673615379) (lf 32437673615379)) (node (lf 29140480991253) (lf 112162668904506) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1022418281489170468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 972886381230080022) (lf 1024123) (lf 1024123))) (node (node (lf 87421577519247) (lf 16912449541) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559987) (lf 138552827412566) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003056068993060733092) (lf 118761215254608) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195157) (lf 999907979665391648) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 1153035864554209312) (lf 155655)) (node (lf 105014031999119) (lf 17046757502) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029082) (lf 131956025983066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 140751447810128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384601) (lf 3391821) (lf 1153049059767681072) (lf 1384601)) (node (lf 11879653543) (lf 837756397747126302) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1144040757645852750) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 999880490666328078) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 91277957880799342247591950) (lf 8855473077860397006892) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 43435743043599) (lf 1022425976594284558) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 972865490374623252) (lf 958563) (lf 958563))) (node (node (lf 10404368998033136959498) (lf 12080021509) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 64324987297813) (lf 12483035194) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1022431475628900388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 140751985098774) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335431) (lf 3195173) (lf 972878685588095012) (lf 1335431)) (node (lf 10805829777) (lf 119855827861582) (lf 10805829777) (lf 10805829777)) (node (lf 12685107373) (lf 15436021862) (lf 12685107373) (lf 12685107373)) (node (lf 66527500754985) (lf 972855594232954892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3473749) (lf 1153025970828460092) (lf 11476787339)) (node (lf 11611234467) (lf 8486421095098641645598) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 1144046255204073556) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 972862191437037582) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1022424877485293588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 999902481301864468) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 918836583665713159) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002839869819446395028) (lf 102262635135034) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 1022418282294476848) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141422) (lf 1153022670011826202) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1351813) (lf 3260721) (lf 140752387866660) (lf 1351813)) (node (lf 125906229436579) (lf 1035945570965700694) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 112156629172300) (lf 17114325179) (lf 17114325179)) (node (lf 1080992018976014504) (lf 999887087601975308) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 1153035866970128452) (lf 7527046280383705464964)) (node (lf 33538124849165) (lf 98967589650476) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 1144040757645852768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911023) (lf 972868788506902542) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 963857190602063902) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132503030849709) (lf 112162266251316) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1044959918186889238) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 972862191973908502) (lf 8389566549) (lf 8389566549))) (node (node (lf 1548449) (lf 688135) (lf 1548449) (lf 1548449)) (node (lf 16577454231) (lf 138552156323916) (lf 16577454231) (lf 16577454231)) (node (lf 139652943757470) (lf 124809066774584) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304291885296) (lf 1153049058291286042) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598033) (lf 3244349) (lf 1153022671488221232) (lf 598033)) (node (lf 127005338427555) (lf 1135032459483644004) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161633475) (lf 119852807913550) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 972880883000770572) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3391851) (lf 1044957173300133968) (lf 2214731791)) (node (lf 8707709976289488486564) (lf 138550008840236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1022425976460066828) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507191877809) (lf 1153030365788028942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 94566926450732) (lf 10268893333) (lf 10268893333)) (node (lf 12148170915) (lf 1144013269854961716) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022420480244023328) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 999895884366217238) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850933027127310) (lf 15301640199) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638710399027) (lf 15435874388) (lf 34638710399027) (lf 34638710399027)) (node (lf 57731139018789) (lf 140754334236734) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 999900283083882528) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 140752387833888) (lf 286731)) (node (lf 7010483411371519295630) (lf 963882479369502796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 15301640288) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394278) (lf 15235530968) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3359055) (lf 1153025970560024632) (lf 1138699)) (node (lf 12416524453) (lf 10603839518) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 1144052852273938510) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 6124994650483552600078) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 97318524510351) (lf 837765193437495342) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 124809066430478) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 7231862348601457147924) (lf 974931) (lf 974931))) (node (node (lf 10671579283) (lf 918833288956182580) (lf 10671579283) (lf 10671579283)) (node (lf 103916265447603) (lf 12483231802) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311374549144) (lf 1044959919126413348) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756268) (lf 6936696432321592819738) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597579) (lf 3211559) (lf 7010609514903689986084) (lf 1597579)) (node (lf 11208532131) (lf 8926462030) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 138554572243056) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 1153035866433257532) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 981871586225799198) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1450033) (lf 963865983540903982) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 124809469132820) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056419) (lf 972886381095862292) (lf 2056419) (lf 2056419))) (node (node (lf 10805797005) (lf 1080966174076698682) (lf 10805797005) (lf 10805797005)) (node (lf 12416606375) (lf 1080966172667281466) (lf 12416606375) (lf 12416606375)) (node (lf 1794253) (lf 1022431476434206768) (lf 1794253) (lf 1794253)) (node (lf 141304358953183) (lf 999903581216161818) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 188423) (lf 3522869) (lf 1153018272770555942) (lf 188423)) (node (lf 6641602578041397330052) (lf 1035947769988956250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 112158239883340) (lf 12819226783) (lf 12819226783)) (node (lf 893003) (lf 7674584201973245181964) (lf 893003) (lf 893003))) (node (node (lf 81605370651179753903570950) (lf 3375461) (lf 140752388128836) (lf 81605370651179753903570950)) (node (lf 103915728511147) (lf 102266124582956) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 1022395190134030348) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913489) (lf 1153018271159943182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429659287) (lf 1035914784640122910) (lf 14429659287) (lf 14429659287)) (node (lf 797232803100295312) (lf 119858847760436) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287650685304900) (lf 1022413882771505178) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852433461) (lf 6125039690877872898070) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701211852940) (lf 14362001415) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1107989974287270038) (lf 14630469710) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520556703776) (lf 1022431477239513148) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227907) (lf 1153011675298037792) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 1153024870511509552) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 117654187327566) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056431) (lf 972881982512414732) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3375473) (lf 17181688024) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 8855355984270085161004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 1044959917515800588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057660081) (lf 122060287361038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780629) (lf 11678048302) (lf 10805780629) (lf 10805780629)) (node (lf 1466515) (lf 1144013269855109172) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1022431475360464928) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 972880883671859222) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326811) (lf 15436144742) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576115739) (lf 17046683732) (lf 34638576115739) (lf 34638576115739)) (node (lf 134705812644037) (lf 124809469526084) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 1153024869437767712) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 6789194542823244169252) (lf 548899)) (node (lf 8191210140627843072142) (lf 1135019264605519879) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 16912449632) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 127558584352872) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3490127) (lf 122060287705144) (lf 5033271307)) (node (lf 15637881001) (lf 10603986974) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 119853210615892) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 7305586271203111387150) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 11677630510) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 1022399588717477908) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 1153012774004375572) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 12550627475) (lf 12550627475)) (node (lf 103916265447589) (lf 918836585008037946) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547387064394) (lf 1022424878693253158) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14020088513050675347516) (lf 999887088541499418) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7674701308757696561188) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8926265428) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 5903633720499123699724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 1153049060572987452) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1134993975838097438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 9298185953719744233562) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 7674566188674247294990) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147925139) (lf 8926461959) (lf 12147925139) (lf 12147925139)) (node (lf 62125695688745) (lf 95663954755630) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080978823225868432) (lf 1022405086409916438) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 122060287410196) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 13690830855) (lf 12684845197) (lf 12684845197)) (node (lf 16577454265) (lf 13690896460) (lf 16577454265) (lf 16577454265)) (node (lf 140202699612375) (lf 140749300326448) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106334) (lf 999913476820959258) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1237127) (lf 3309881) (lf 1153025969352065062) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1135026961925505114) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1144019321196232862) (lf 1026932873280389196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909387) (lf 7674593209172499939340) (lf 909387) (lf 909387))) (node (node (lf 96217938911371) (lf 3506533) (lf 122060287819846) (lf 96217938911371)) (node (lf 97318390243469) (lf 11543412780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 1022405085738827788) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992432) (lf 972880883134988302) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7895918115861830975622) (lf 810742494416699399) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 131953475846196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 124809066528794) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 7231844335302459260950) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 34636831121435) (lf 14630469639) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515577) (lf 16107044942) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 1044959920737026108) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 999890387479085088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3293509) (lf 1153029268558086192) (lf 1646727)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 125907571876035) (lf 1135024762163740750) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859755) (lf 972891878117212172) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 26941189349391) (lf 94564443078700) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1022401787338113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419117745) (lf 1153049057485979662) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563942553) (lf 981880385338818606) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286643) (lf 8855473082258443518004) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 140752723378208) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583224) (lf 999903580947726358) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 105014166282383) (lf 16107233392) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550600218) (lf 126458199326806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229124) (lf 124809469542470) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260687) (lf 7674728328156437577760) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 999895885305741348) (lf 1335429)) (node (lf 1297054836638023696) (lf 117656670355534) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1423205656064065580) (lf 15301804132) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 57731273498665) (lf 140754334580840) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 3342673) (lf 1153049060304551992) (lf 10403029131)) (node (lf 3959791659) (lf 10604183582) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 126451891093588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 5903651735997144842254) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 125356003328046) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1022408384810631188) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056437) (lf 972878684514353172) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 98964099989511) (lf 14698373275) (lf 14698373275)) (node (lf 134702591025301) (lf 1080966172667134010) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070931) (lf 124809066627110) (lf 14967070931) (lf 14967070931)) (node (lf 17249050813) (lf 972874286870429722) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 303109) (lf 3457327) (lf 1153035864822644772) (lf 303109)) (node (lf 88255274414891845003001860) (lf 138547525812308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 1135019264605536332) (lf 69823216607263) (lf 69823216607263)) (node (lf 1080992019110461608) (lf 1153006176397639692) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 3539291) (lf 140751985426494) (lf 13758472331)) (node (lf 33538124898341) (lf 981871588239163422) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012101) (lf 9372081016405773746266) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 7674584203072756809742) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 10604306462) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795094032) (lf 1026916380605972526) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1022424877619511318) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 5903651740395191353366) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894357) (lf 638983) (lf 12684894357) (lf 12684894357)) (node (lf 12819259543) (lf 125358016593996) (lf 12819259543) (lf 12819259543)) (node (lf 139652943790294) (lf 1022420481854636088) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 1044953871141371930) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 139271) (lf 3440955) (lf 140751985229862) (lf 139271)) (node (lf 10847144907794660253702) (lf 1035953267681312868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13624713411) (lf 9371981929517390020684) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 1153018271025725452) (lf 614443) (lf 614443))) (node (node (lf 783713206245908614) (lf 3457383) (lf 1153049061244076102) (lf 783713206245908614)) (node (lf 130304007577741) (lf 125355869110316) (lf 130304007577741) (lf 130304007577741)) (node (lf 981896882577490058) (lf 1022418279878557708) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192074449) (lf 972881982646632462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410071) (lf 963864887183458348) (lf 3825410071) (lf 3825410071)) (node (lf 3959840803) (lf 8855355988668131672116) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 1022407286104293408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 1153009475603660822) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 786439) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622761) (lf 14362001492) (lf 12416622761) (lf 12416622761)) (node (lf 1859779) (lf 936853182742134846) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 972874287273082912) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3260743) (lf 1153035865627951152) (lf 1646725)) (node (lf 3825606697) (lf 98966650126366) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 139646433230926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 140751985016844) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3473779) (lf 14026940559) (lf 14026940559)) (node (lf 25841409253391) (lf 8486466138791496826924) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758931085) (lf 792711606386950158) (lf 13758931085) (lf 13758931085)) (node (lf 9445818464107209818288) (lf 999881590580625428) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738740763) (lf 1080959577141149742) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 12482887738) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 1022420480512458788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1153030366324899862) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076311) (lf 16912523388) (lf 122606218076311) (lf 122606218076311)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074083391570215076) (lf 124809066971216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227925) (lf 1153030366995988512) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286727) (lf 3211543) (lf 122060287508512) (lf 286727)) (node (lf 122606218043535) (lf 112155421147141) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150619963546) (lf 14630715482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 140752723771472) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646745) (lf 3440973) (lf 972880885953560632) (lf 1646745)) (node (lf 12416524455) (lf 8412553054010376405022) (lf 12416524455) (lf 12416524455)) (node (lf 56630151028807) (lf 1135039055815114830) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194605) (lf 1153002877996924942) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 91277957943850287122169870) (lf 1035922480349102124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551622) (lf 936826794463068174) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 999887088138846228) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501148690) (lf 12080685108) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93089501971846011145191444) (lf 125356808634426) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564376776) (lf 118758262464548) (lf 14564376776) (lf 14564376776)) (node (lf 2056411) (lf 1044957169407819798) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597575) (lf 3260709) (lf 999900283352317988) (lf 1597575)) (node (lf 88521290481808) (lf 125353251864654) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642341) (lf 999877191997177868) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3490133) (lf 1153029269363392572) (lf 13624270987)) (node (lf 12550774955) (lf 8855355976573503766558) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 1144052852273938516) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 999883789201260558) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 139649654702126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 936830092997951508) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 1153024868632461332) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868939) (lf 102263507501114) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857884217955877012) (lf 1144016568389894202) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698504347) (lf 1022420481317765168) (lf 14698504347) (lf 14698504347)) (node (lf 14093884496544902529086) (lf 972880883940294682) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3309873) (lf 1153049058962374692) (lf 1613957)) (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911243935) (lf 1035940071327039564) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 1153009474932572172) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3473761) (lf 122060287803460) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1035953266674679908) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 1153012773601722382) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044749778950) (lf 981871589245796382) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 132503030849681) (lf 12080234548) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569875) (lf 140754333909014) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 999883789738131478) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220749) (lf 1106004) (lf 1220749) (lf 1220749)) (node (lf 16577257623) (lf 139651667968076) (lf 16577257623) (lf 16577257623)) (node (lf 23623114832) (lf 1044959920468590648) (lf 23623114832) (lf 23623114832)) (node (lf 17249059056) (lf 6125057710773940551712) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 335897) (lf 3277117) (lf 7010609521500759752752) (lf 335897)) (node (lf 15503515811) (lf 1144039658738401380) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 6443139150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 999902480764993548) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3457387) (lf 140752388227152) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1022431474018287628) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 972891878251429902) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 12148170899) (lf 1080962874132299828) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022421579755667488) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 1153018271696814102) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551816850382935736334) (lf 15301927012) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638710399019) (lf 16107044948) (lf 34638710399019) (lf 34638710399019)) (node (lf 107598678076773038304280644) (lf 1022425980218163268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 8560118000500578123808) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 1153049058693939232) (lf 548875)) (node (lf 8191075032088930599054) (lf 981896874993221639) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 15435874400) (lf 33539064504365) (lf 33539064504365)) (node (lf 8781695141208057757862) (lf 127558584303720) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1006739467) (lf 3408207) (lf 1153029269094957112) (lf 1006739467)) (node (lf 15637749925) (lf 10603888670) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 1035945568885194836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 6936651389728249266190) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155303) (lf 837765196256067630) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 124809469083662) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 972867689397911572) (lf 974899) (lf 974899))) (node (node (lf 10671579275) (lf 98964972666932) (lf 10671579275) (lf 10671579275)) (node (lf 101716973740197) (lf 138550948364346) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 140752723410980) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 7010483408616565243930) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3227943) (lf 972880884611383332) (lf 1335443)) (node (lf 11476967587) (lf 138546787237895) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 139654083887216) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3473751) (lf 122060287737916) (lf 1155085)) (node (lf 11745452171) (lf 86867861684254) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 6936696425724523053070) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981044251920580612) (lf 1105925) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 26941189365801) (lf 1080959575597367342) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080978823225868432) (lf 1044959918052671508) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056403) (lf 1153030366190682132) (lf 2056403) (lf 2056403))) (node (node (lf 1319067) (lf 102263507845178) (lf 1319067) (lf 1319067)) (node (lf 12416606359) (lf 1135009369001033786) (lf 12416606359) (lf 12416606359)) (node (lf 2072795) (lf 936845487771353136) (lf 2072795) (lf 2072795)) (node (lf 141304358953151) (lf 1153025968546758682) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 319495) (lf 3178809) (lf 8560118003799113007142) (lf 319495)) (node (lf 8412490009117514285188) (lf 1035947770123173978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1144026463994642508) (lf 17114325167) (lf 17114325167)) (node (lf 892971) (lf 972867688861040652) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 3391845) (lf 1153049061109858372) (lf 81605370723237347941498886)) (node (lf 97318390292621) (lf 837764093925867564) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214667) (lf 1022398488668962828) (lf 5302214667) (lf 5302214667)) (node (lf 62129722695761) (lf 972878684111699982) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 1080950780913909790) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328744) (lf 12080382004) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1531287650685304852) (lf 1022420479841370138) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549861) (lf 6789122477532624715798) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (node (lf 1107986675349635222) (lf 786510) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 193520556703776) (lf 118759873077308) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326211) (lf 6789149504627947126816) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3547567) (lf 972881984928333872) (lf 1187975)) (node (lf 2751782949) (lf 1144040758250029158) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 1026938369496236110) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 1153025967607234572) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3408241) (lf 140753059381352) (lf 5435957261)) (node (lf 1433647) (lf 918828890037256236) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 140752723214348) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419314385) (lf 140751985033230) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416393365) (lf 95666571952174) (lf 12416393365) (lf 12416393365)) (node (lf 12550824099) (lf 8486529193584326639668) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 124809066577952) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 999902481436082198) (lf 2023639) (lf 2023639))) (node (node (lf 88521357582479) (lf 16107044869) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576050203) (lf 119861129461846) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705812644005) (lf 1044959921273897028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 972881983854592032) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 6936768495413189017636) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1144026464598868044) (lf 1318945) (lf 1318945)) (node (lf 1423171021246464044) (lf 17046683744) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243941) (lf 17181728990) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3539279) (lf 1044953873154637880) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 125354929586206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044291) (lf 125352379449428) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980517101) (lf 972859992413749262) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 1022401787740766228) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 1035926879268028468) (lf 14698111123) (lf 14698111123)) (node (lf 134702859493557) (lf 8855355991966666555450) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547387064346) (lf 1022425978204897318) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17249050869) (lf 1153009475872096282) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1089541) (lf 3457325) (lf 972881984123027492) (lf 1089541)) (node (lf 55528894341157) (lf 125353251864660) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576082975) (lf 112155823816780) (lf 34638576082975) (lf 34638576082975)) (node (lf 132506789404841) (lf 999881590043754508) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 1153030369009254462) (lf 9887797121270128132100)) (node (lf 1417261) (lf 86867861733406) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 9298194960918998990938) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 972865489971970062) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147957909) (lf 810734803271188510) (lf 12147957909) (lf 12147957909)) (node (lf 11215841098488869093392) (lf 8855401021365870575662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1044953870738718740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269901) (lf 13691314252) (lf 1269901) (lf 1269901)) (node (lf 12416508055) (lf 117661435084876) (lf 12416508055) (lf 12416508055)) (node (lf 122610245099679) (lf 140752723509296) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106302) (lf 8560226083593100328986) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1368199) (lf 3326265) (lf 1153030367398641702) (lf 1368199)) (node (lf 1368103) (lf 1144034161180262490) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 8855473095452583051340) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 7674638245168773726220) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 1044953874094161990) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1022407284762116108) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 999902480899211278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 11543814188) (lf 1253401) (lf 1253401)) (node (lf 1080961228892078224) (lf 12080578612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1540295949585891398) (lf 138003608715290) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2023543) (lf 972865490508840982) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 14630838362) (lf 18144022421519) (lf 18144022421519)) (node (lf 66524279119913) (lf 983118) (lf 66524279119913) (lf 66524279119913)) (node (lf 811043) (lf 140752723607612) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3342661) (lf 1153030368069730352) (lf 1187973)) (node (lf 3288670245) (lf 95668115193886) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311491) (lf 1135026961187029070) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056395) (lf 1153035863212032012) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3359091) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994343) (lf 1080958476085739564) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432133) (lf 1022405085873045518) (lf 14027432133) (lf 14027432133)) (node (lf 9445818464107210014928) (lf 5903633724897170210836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14564139161) (lf 95666572099630) (lf 14564139161) (lf 14564139161)) (node (lf 31339638579221) (lf 1035926878395613236) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068439) (lf 1022408385884373028) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264484920) (lf 1153025968278323222) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 122606352326799) (lf 1089656) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229092) (lf 1044959921408114758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326223) (lf 8560172043696106668064) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 8560081973902582349860) (lf 1597573)) (node (lf 10625756950164884619280) (lf 117653516173319) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 138553766936676) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642343) (lf 5903597691702104670220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3375445) (lf 7231979464182001549372) (lf 11476770955)) (node (lf 3959808043) (lf 138549069316126) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575462789254) (lf 1135033558256894036) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676941) (lf 6936669404126758780942) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192777) (lf 1022413882368851988) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 999900282278576148) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 1135009369000886330) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070923) (lf 1044959919260631078) (lf 14967070923) (lf 14967070923)) (node (lf 16980549821) (lf 999895884634652698) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 565253) (lf 3522863) (lf 122060287541284) (lf 565253)) (node (lf 99517145063587) (lf 981902375437156438) (lf 99517145063587) (lf 99517145063587)) (node (lf 1432213954964701214) (lf 1144026463994495052) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8855486620552901755048) (lf 6125039685380314759180) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611021453) (lf 3318163) (lf 140752388079678) (lf 11611021453)) (node (lf 33538393350181) (lf 9298140884738121613342) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 1035953265466703968) (lf 14564335817) (lf 14564335817)) (node (lf 17114734831) (lf 972867688995258382) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830836371475) (lf 86870344712222) (lf 47830836371475) (lf 47830836371475)) (node (lf 11216124826914660876304) (lf 102266661453876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1022425977131155478) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 6936669408524805292054) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319061) (lf 1105998) (lf 1319061) (lf 1319061)) (node (lf 12013854871) (lf 126457528238156) (lf 12013854871) (lf 12013854871)) (node (lf 122610177982622) (lf 1022424879901212728) (lf 122610177982622) (lf 122610177982622)) (node (lf 141304359002353) (lf 140751985131546) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204807) (lf 3473723) (lf 140752387883046) (lf 204807)) (node (lf 11745435815) (lf 1080989263820882020) (lf 11745435815) (lf 11745435815)) (node (lf 14161584323) (lf 1080976068808933452) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 7674674273965792755724) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783713206178758790) (lf 3506535) (lf 122060287901776) (lf 783713206178758790)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1022420478901846028) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 999903580410855438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797333) (lf 1026915281966759980) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 9371864822732938641460) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 1022408385615937568) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 1153011674626949142) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870935) (lf 1106016) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416622745) (lf 14630469716) (lf 12416622745) (lf 12416622745)) (node (lf 1859747) (lf 1022431477373730878) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 999895885037305888) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3293511) (lf 122060287639600) (lf 1253521)) (node (lf 7046832169) (lf 8412526032412612132894) (lf 7046832169) (lf 7046832169)) (node (lf 1026930679425286276) (lf 125352379449422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 140752387670028) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 34637770743823) (lf 9298122878036193493036) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 1022413881966198798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464106941382832) (lf 1153003977911222292) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738707987) (lf 95666438078510) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 12482936890) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 1022424878559035428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 972891878788300822) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031887) (lf 16912449543) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276699) (lf 14630518874) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 122059750137936) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 972891879459389472) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548871) (lf 3227927) (lf 140751985180704) (lf 548871)) (node (lf 122608365592727) (lf 112155421147143) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224218816401005428890) (lf 138553095848026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608413863) (lf 140751448006736) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 3457357) (lf 999902483717783608) (lf 1646761)) (node (lf 15637749927) (lf 9297996769550045495326) (lf 15637749927) (lf 15637749927)) (node (lf 56630687899719) (lf 1144046255204073550) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 1022431474152505358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 1153009475469443092) (lf 958515) (lf 958515))) (node (node (lf 10404369013426501148682) (lf 12080021511) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311374549144) (lf 124809066610724) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 140752387751958) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3309861) (lf 8560118002699601379364) (lf 1204363)) (node (lf 1335331) (lf 126452763508814) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 139653412798566) (lf 16980091067) (lf 16980091067)) (node (lf 66527500738633) (lf 1152999579327774732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3359063) (lf 1153030368875036732) (lf 11476885643)) (node (lf 11611234443) (lf 9298077834343338311710) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 9298140915524447191126) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 1153006176531857422) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 918829987132964910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 1022431474555158548) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 1153025968144105492) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 102263507550266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424645268) (lf 9298122885732774887482) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 1022424879364341808) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884832141374) (lf 1153024869035114522) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1105927) (lf 3424565) (lf 6789194543922755797030) (lf 1105927)) (node (lf 125905692598437) (lf 1135024762768031830) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866543) (lf 963882478497087564) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 6789140486433576091660) (lf 893027) (lf 893027))) (node (node (lf 43433863667727) (lf 3490145) (lf 1044953873959944260) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 810742496161595436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1080989262948466788) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788341934) (lf 7674638246268285353998) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10256777031044682629126) (lf 1026907585385365534) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030833321) (lf 12080283700) (lf 132503030833321) (lf 132503030833321)) (node (lf 981902380672499858) (lf 1022405086678351898) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 1153006177068728342) (lf 7852564565) (lf 7852564565))) (node (node (lf 1548437) (lf 14362001413) (lf 1548437) (lf 1548437)) (node (lf 855785096216887446) (lf 688206) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 193520556703776) (lf 140752723574840) (lf 193520556703776) (lf 193520556703776)) (node (lf 17249042672) (lf 972867690203217952) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 598041) (lf 3309885) (lf 972880885416689712) (lf 598041)) (node (lf 15503581351) (lf 1135033558861054054) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8053751886) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 1153024868095590412) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3506539) (lf 1153049061915164752) (lf 5435957263)) (node (lf 8707709976289488486540) (lf 918828887218683948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386436) (lf 124809066414092) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347153) (lf 999913476015652878) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416393367) (lf 810743599498428462) (lf 12416393367) (lf 12416393367)) (node (lf 1532083) (lf 98964100251700) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1022424878290599968) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 999900282412793878) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615247) (lf 15435874309) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399003) (lf 983124) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076773038304280612) (lf 1022431477776384068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 1153022670414479392) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 8560036937906308562980) (lf 286739)) (node (lf 8191210140627843104918) (lf 1035940073407561804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 16107044960) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 17181638755) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 3440975) (lf 1153030368606601272) (lf 1812045835)) (node (lf 12416589993) (lf 117658348077086) (lf 12416589993) (lf 12416589993)) (node (lf 98531217785703672605851654) (lf 117655797940308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 7010438366023221690382) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 1044959917650018318) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007667) (lf 999889287162134548) (lf 1007667) (lf 1007667))) (node (node (lf 12550660251) (lf 963869285229969460) (lf 12550660251) (lf 12550660251)) (node (lf 101716973740181) (lf 139650460008506) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564262040) (lf 1022413883576811558) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756220) (lf 7231844337501482516506) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597587) (lf 3260711) (lf 999902482375606308) (lf 1597587)) (node (lf 12013838499) (lf 138547525812302) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 16912449656) (lf 16980091053) (lf 16980091053)) (node (lf 108807456308923179341512744) (lf 7674512144379207122956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 140751985410108) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 1026907583170592798) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 1035947767908532314) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7010483402019495477262) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981059645284720644) (lf 1089543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 26941189365777) (lf 95665565319214) (lf 26941189365777) (lf 26941189365777)) (node (lf 131955422757008) (lf 140752723279892) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859795) (lf 8560226080294565445652) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 13690830853) (lf 10403094669) (lf 10403094669)) (node (lf 12819308711) (lf 9298185936127558189114) (lf 12819308711) (lf 12819308711)) (node (lf 2072781) (lf 124809066709040) (lf 2072781) (lf 2072781)) (node (lf 141304358887615) (lf 1153030366593335322) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 581639) (lf 3227961) (lf 1153022670817132582) (lf 581639)) (node (lf 8412526037914533249156) (lf 119855693889626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 8486529206778466173004) (lf 17114325151) (lf 17114325151)) (node (lf 909411) (lf 999889286625263628) (lf 909411) (lf 909411))) (node (node (lf 81605370723245044590043142) (lf 3424613) (lf 972891882009526342) (lf 81605370723245044590043142)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521091) (lf 1022399588180606988) (lf 6107521091) (lf 6107521091)) (node (lf 62129454063665) (lf 999900281875922958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 86870345056286) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 125356405981236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308434414017740820) (lf 1022424877887946778) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 6936696430122569564182) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 14630469637) (lf 18144022454295) (lf 18144022454295)) (node (lf 1107989974287171734) (lf 15301640270) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 827491) (lf 124809066807356) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 6936723457217891975200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3195205) (lf 999903582692556848) (lf 1253511)) (node (lf 3288670247) (lf 1135039056419192944) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 1035945568885194830) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 972886380558991372) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3441009) (lf 140753059430504) (lf 3288604689)) (node (lf 26941189349415) (lf 94563637772332) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432139) (lf 1022398488803180558) (lf 14027432139) (lf 14027432139)) (node (lf 141303419314353) (lf 1044957168870948878) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 138003608764448) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583272) (lf 1153024868766679062) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 105014166282391) (lf 16107217008) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 14362083414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108474179749) (lf 140752723673156) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 999903581618815008) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 7674638258362913259556) (lf 1138821)) (node (lf 53328528793625) (lf 5637783557) (lf 53328528793625) (lf 53328528793625)) (node (lf 1423205656064114732) (lf 126459138850916) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66527500755045) (lf 17181925598) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5033385995) (lf 3244369) (lf 140751985377336) (lf 5033385995)) (node (lf 1400875) (lf 126454441230366) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 1135032458745249876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177933) (lf 999881590177972238) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 1022405086275698708) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 972874286467776532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 1035926877187244039) (lf 12550627467) (lf 12550627467)) (node (lf 101716973625493) (lf 102260219166778) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 936839988602601510) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304224719037) (lf 1153011674895384602) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 106501) (lf 3522861) (lf 972886382169604132) (lf 106501)) (node (lf 88253503491431971867082756) (lf 125353386082388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 963882476215320652) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789388489) (lf 1153003977374351372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 1153035866567475262) (lf 9887797121270329483268)) (node (lf 33538393350187) (lf 1080950779504394270) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399365) (lf 9371981937213971415130) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 999887087736193038) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 837756401035460638) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 91882494582086001678942224) (lf 9298122879135705120814) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 140751985082388) (lf 2007157) (lf 2007157))) (node (node (lf 1548443) (lf 638981) (lf 1548443) (lf 1548443)) (node (lf 16577405095) (lf 119860458373196) (lf 16577405095) (lf 16577405095)) (node (lf 140202699612319) (lf 140749300523056) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099733975230) (lf 1153035864151556122) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1630343) (lf 3359035) (lf 1153035864956862502) (lf 1630343)) (node (lf 10846892702916925472774) (lf 131950321729632) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 1035940072535146572) (lf 4765294659) (lf 4765294659)) (node (lf 811083) (lf 972874285930905612) (lf 811083) (lf 811083))) (node (node (lf 711647915559436422) (lf 3408231) (lf 140751985492038) (lf 711647915559436422)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 13577312604388730732592) (lf 1153024868229808142) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910037) (lf 11543830572) (lf 1677910037) (lf 1677910037)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 1044959918455324698) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8523817079) (lf 999887088273063958) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121431) (lf 786437) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279119897) (lf 16912449614) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876195) (lf 140754334220348) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 1153012774809681952) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3162439) (lf 972891880533131312) (lf 1253509)) (node (lf 3825541157) (lf 9297942726354516951070) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 126450683084878) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056363) (lf 122060287344652) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3391859) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 981879282807242796) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432077) (lf 1022407284896333838) (lf 14027432077) (lf 14027432077)) (node (lf 9445818464107210014896) (lf 6789077440436839301140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 1026916381612605486) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 1080962874669400116) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 1022413883442593828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988130267192) (lf 1153029266813255702) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 122608365609119) (lf 1106040) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124557991190806554) (lf 14362280022) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8707908163813707907236) (lf 140754334302278) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178773) (lf 1153029267484344352) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 1153018272636338212) (lf 1138823)) (node (lf 1297089471455625232) (lf 117656804573262) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 139653278580836) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243881) (lf 6493893502061884063756) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3391829) (lf 972881985733640252) (lf 13624254603)) (node (lf 3959775243) (lf 139648580960286) (lf 3959775243) (lf 3959775243)) (node (lf 1035945575395639430) (lf 1144040757645852756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 7010456380421731205134) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 1022418280415428628) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 1153022669609173012) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776331) (lf 12483354682) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424759972) (lf 963872580610719802) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 140752723427366) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 1153018271965249562) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155205) (lf 3211569) (lf 1044953871812460580) (lf 1155205)) (node (lf 99517413499043) (lf 981902375571374166) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 963882476215369804) (lf 12819325103) (lf 12819325103)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758505101) (lf 3375457) (lf 1153049060707205182) (lf 13758505101)) (node (lf 26941055082509) (lf 9371927861033094037534) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 126451891093600) (lf 15638077641) (lf 15638077641)) (node (lf 16175194287) (lf 7305658328797149446158) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256524826167014998022) (lf 86870478929950) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318524526761) (lf 837768491972378676) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1022431474689376278) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 7010456384819777716246) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894349) (lf 688133) (lf 12684894349) (lf 12684894349)) (node (lf 12819161239) (lf 131955086458956) (lf 12819161239) (lf 12819161239)) (node (lf 1144036915530088606) (lf 936849884207251512) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304291885296) (lf 1044957169676255258) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 204817) (lf 3506491) (lf 1153049059096592422) (lf 204817)) (node (lf 15503532199) (lf 125353252028516) (lf 15503532199) (lf 15503532199)) (node (lf 13624729795) (lf 9372026965513663807564) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 1153022669072302092) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3342697) (lf 1044953874765250640) (lf 1187857)) (node (lf 130303739076749) (lf 131952938975276) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1022421578413490188) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 1153025967741452302) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410069) (lf 1035922481355735084) (lf 3825410069) (lf 3825410069)) (node (lf 1482931) (lf 963869282075787316) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1153012774138593302) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 15301640197) (lf 34636696870927) (lf 34636696870927)) (node (lf 101716906541208) (lf 786516) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 124809066823742) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1153018272367902752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3342663) (lf 140751985311792) (lf 1384593)) (node (lf 7046897705) (lf 102265185058846) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878448541828) (lf 126451891093582) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194661) (lf 1153049057351761932) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 34637770711055) (lf 8855419034664868462636) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 1022420479036063758) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818463007429755056) (lf 1153006176934510612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738707979) (lf 1135002771930857479) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1022425978070679588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 1153035863883120662) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076303) (lf 16912539772) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 124809469624400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 999913477223612448) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e40c9164a4bb059c044525b861a09a2401c90f100523de48b88f70e2d496692c8acb081e2b0a92cc41108262cf23eec7dd00d5492610e9149a492201a3fcc9110ff11f8e3f191490679495e03580af24ab491c3ec5253903a087a928c10d0281493e619843716454936029805507a123e648488f90e2d492e40c87ed921e1fb2924c901103946063b0855523021802923c9110fc549160a883cc9bef05cc08180889b43386c6d085ff1bed490e0828088a4831f8c4888804a47f119c2a5523d80d608e491dc8230fb11f763ee812d11d21ff291cc7db1202225a91bc349011148d60288328a46703ec044523182ea0222917cc1d245b1a3c56d522b853610441f952298686489e35f8324a44b43f43a1864b0f15488e29e8461092d48860c791078846441a90fc36f06da46b28e4c7830d8a4722430c86110da22ea90ec7830ec61b043da5129a25222c28f6c103044946468f687b49157242445548e18cba1b448c888e091272324449521b820e022290cc86d10c1236e47988da9243248442b87a58ef61e9438683eea42f23042e45215a25a244a909c6d306560c82908c6630cbe113c879520f8a76164a906c77f02f6165a905c1070a6648260438354a40f467433d5205922e23028d1c787088e1b1433d85a709b2135c8d18408a407244c445c923111518162e88604a4031d7435787a2a3ff03e406b51a386da468a8fec48b0c01467e3ea919ea3f718ec8fcc28f07bd47de2b983d0a3eb060440c880d921e20328f9c81f22cf459c035484f9202213a471c8e3122e2232429c8bd10a547c629d85568c0f181c31f51ef8d2e1bd28f6c729080147ae35487a291cb239432e51e98d7a1eca8f3c7650f6546be3c3873306da0dbc8d785a88f9f1f3c48a51e58a221b528f1c367230d463e3be84c90d1a463a8f0c2ab0cf5477e0c78588a3b71a8c8ed51dd854a108c8edc0c105cd476649188b0a33f1df42cb85950ca6467a3d4c77b0f51231e35a87a88fab1de449089250faa1f3c48988b323b11f463e888c6a3b3165c2ca864b0e0a1e2a2c4c78706ce110420145858b0a02142c451d78f0e11243dd435185220d2a1a6c35100fe0d328eac7870342466a8e9c76d02a20f428e8c8b10faa23ac36a45818eda0f422bdc5810e4e15ea8e7c77b0f16460c8e6c77b0eba1abc3d251cb8f7a1ed28e4c4470f69471e22687b4a38b0a1c14085f4a38717642ee8268a38313a48ba88810e2246fe3ea88e10cb946f632e830111c6245c41c4ff58d323fd4171834304d122e63e888b8a3771a348dcc77b236a1e2c8dbc9130faa22c4490911ca36b132c35a877b0e021c143d1852f0b2546ce48b88b2a36313648d7c4d7006546b626a84d1006546ae3d1852f8a5e22ca8d4c735234f02a423181250065469621286a105c5468e1b78032a3432364493519f8e161e8a8cec5db0bba00ca8cdc53d0b6a16a28ccc75f0f45221e4798886a32f24a43d151958da6464e48a891711d9464649188eaa31f24943e788b312421f54489878b0e0a164a8c6c77b0f49462e2eb874d0d3617d28c4c5d70d3e454a8c3c76d02a20f2a8c2c0c105c9460e8b68920907b1ccc2c147d38fa620f246cc90911b143fe87f865c8c0b122c302518191b623cc456517f81fe0d4a8bec65d116e23cc472517b81820ba28bcc64d0cb61b541798508a2ef14f43b685b502a2160a3d1c77b0f4545d62c984e922e722c44918880a2e305d41ef516f916245b64918912907723cc41d516b81ba036c013807d02a545a608a8136a2cf23a43ee43a788b212621cec043050208ac1274187873a1c841d34185830e00240c2516581d2086a08cc11b02321cd28b1c361080145863b68152a2bf0d7c1e550f58ed643d28aec55d0ac61cd28adc04102da02228acc22b0499455e02a82a1054609a28aad1530cf61e140d34ff585060a041714ff39fe63fd425490009fe712b42558ff2a2a71e1c152867aa2a301541428088a29f09ec1ec514d85421a8c8a5c4d30cf54526488883e8ae315c42b58734a28f12c4298500da01a1b3c801514585ae0d528a1c4bf0dda1902387c7130e1e1c3432e860311c6245c46b48239222208a8a0c171044921de48788768f271de442b885f0faa1f4448988b90b2a165c382864b0f25078e21a80c703c544fe15282e9036a101a89ec7810d361d343cf513b897e022289cc6470c9a1c5c1f7913791f2242442d513580fa161a899c8890cba1f4447351318a6e1552897c53d0f0a16a426b8498a25b248c42b512ba2321712894c923117d14be3e789248a5314a4040852ea24f143c26384e8a1ef43dc2d45125841e0c441065123815a08cc17445f38bae17ca890c80712021fc288fc76d0e6944763bd86b509961e8c3858592a23705ec1fb5119a1f222fa88bc7910c9a0fba88ac7450d1e104c3c651138ef61e9c3d487010c8a1e32888c92510b3245c42c510f86b20fba886c50f0b89442e25d8640a2131dec45888b30faa1f3c48989250f1619143d15107854a1012882c17b053a165438a83f6a2071dec3d389250f9e22cc264869122061c442c951038ef61adc14c87a52203197449290ff922e238a87ec77d0a72164a87dc77d02f60fca87cc923124143de2a18545006543d62ec86c304ce1842879c7670f7543c6263848b0a0918ee03e808306a918e631c80870c75) (ReplayFast.packedGroup 6 0x4b362b0858ca5971f442e252c98a764b1e2648592a58b246c4489292a5873ae40eb8e98a57f0a2412952bb852218f2951c4cb0b254a562a5927b914222d2939c73d0edd499e2648596a4b701ac422833ca4a311b42f2522b8d420d32912c29d07ed483e2eb85f30bee1c6c3a882890cf60b2412551fd85221902447c88f115615528e5c0f901b5471e14c88e4a383416c2ff90d6a347132487e51918efa47028c0c03724f545ee15591a2a2f31ae48bc51758efa45d289fc787227d441621a9104a22f1de488b516d85364afa8b5c051257545162eb9294a27317448c0512f8ef248927fac0551fe943de3c290f68c93192489c511b8ec247f2887c783232143c602b912ea1431dfc88d49238d6243c248bc5d1254524463c1916c921f1e0c8e349098efe443a483c04b24a124062e8926691ff1e0c93948fd80aa496a47dc77b214123d63bf922a91e71df490748f180a645aa474c6a322f523563c191ca919b03fc8a243f38efe0fca2f2c5cf0bc904ae01c812a8c0317443004239807608e211dc03b047508de01d823688e300f4238446f807a11ba059c037016502d601b80b4815f00dc05740b1806e02c205bc037016d050e02581428283012c0a041478096051a0a2c04b028904fe025813e8193012406440cd80920332065c0490195033e02480ce84b3013412c4257809a095a097c039025d096e026825a825b00e4096448f809e123a248c04f09211236027848c8f4f1dec3d346038ba2180a441c9171105227e48b889e9193245c46647d992461f62453c92311a9226649188a6905f23a4417482591d220923f3c8e90fcd210e47488428fe723a43f9487b91d22262438c8e910f51f2e48087ca90db2404438482d920220b2403c901100d1fee48087fa909721b4425483790da20da40bc86d102d22be46488ae914b2324452488991922222472c8f311c9237e47988f0919f242448348479212211a450c909114121d648488ce90d721ac43a48bd90d6237a44dc86b113521fe435887e90cf22f44334845917a2112418c8bd1061209e45e88268f9324443e4486f922221ba407c911101d21a648788689053243c414471791fe1c5a473c8fd0e2d1f7e47d87168fb323d438b465d91ce1972035c7df00d51f5e3ec806a8f9b1f5c03540158f9a00523e5c7cb00291f263e480149167245c4598598918f1dec46343ef8efe0fba1fbc77f07ed0fc63bf83f087eb1dfc1fa478b8ef21e2a3c8c7790f21165e3be85968b271df42c945958efa16522ccc77d0b31179e2e785e68bd3173c2f4529f80ae4a7a94ec05125394a462ed9290a4ef1e0c93b51ff80a247fa93ac5d924e9477635191dca447015c91151078f0e441a910c787244148a61509228a3d31e0c8f451e78f06479a8b0c05322c147162eb91c4a2d301048b443a780ae0e9a8d2c2a523494b0635a9198a3371e148cd51638f0e458a8acc28122b1450e149914284d30154134449b80ae126a24fc057093d126602b8498892f015c24b449d80ae12723dbc7830f6d1ed63c187b48f731e0c3dc47b38f061eca3ddc7830f7543ce3c190f2849b010c12644098f0e10222d4c7850b5108c62ee823088cb176c23240d980a2036206ec05101b918462ec861082a7014c0a940db80a2036a06ac05101a9035e02880d6818700fc0614137808204da2fac5d70be917e62eb85f88c1f1764307460d8bb21832305c5d90c1518262ec86088497010c12542538086094a127c043049d0946021825088f7011423d4479808a11e223fc04508fd11f6022847c8903011424044018f0e1002201c787080510163c38404880f1e1c20351158ef244522fbc5d70bed17ee2eb85fa8f3f1e043cf52a180a24a825d4c77917514a663bc92989f1f010c7c752818d324a028e1c05523854afe20892be91c7238c32e52bf82f61e4c87d52bd85820af472852bb81aa028c95cc0a50cf54ade035812b0ff21f627ebcf991fae0744762485790ae248c481876ea56b30ac591833115c54ace24d85db08c21cd2958c735024e4aaa957c67305620abc39a92ad8a7e150401952ab8ce619c4055919ca55300bc01384daa54f118c26d92a5804e151a951c6af0c054a8607d929ca53f117c24c529d814a035a5d4c77d0efe2ea2162c68b046a0b1294dc3670882474a94cc77d0ef632ea94bc0570af54a562ee8673049e0b92949c4c70a1e1422829cedf05ee414a948c4b309721192947cc2509162fe27c7c0710046093a758ceb11ea6076c7c7528d853a481621b928c922b481448a528d8d6e24863bc8920a5171d04343878d8ef21e32944c2a505c921261c382c5109220d64798834a50f132c87e478f8ef21e3a887c29d221d0b2e165867a860309541958300a2db110c93b50a18a761652490c78d22da248284ed09d214122464798890a13b178c84e52858b3e069a941c04100860d8420f83a491a30e1c46888f310914a0601f804306860a841724833919e2424419527f8cde1bea89bd1370e2d49f61368d9ca4ab4954035527b80d6495405b527980ea01e41a552778d7a1ed293ac6bb0c1549ce2dc91e8916322c44919271917e1712937d17309cd49b61b383c8a4d723cc46852698f061e1c1888452a4cf1abc30047db92021f6c0355239a47201aa932ca75086e29fa91dc06b247608da931c39d0799498646789091231)) (q (ReplayFast.packedGroup 6 0x507e1b3941ea87314dc2a6543781ee036aa1ac12b28671fe440253b98d6e4632757c1db1d5d27b69dc89ed286316b460153b9a856167c2d593c10f6230ac9ea9107277224743e88c0f17a644345df542f86ce0f2aa08d411273950b615593d6a85727b460151c9888e0aac8e48729081150a639c878ea7732d949dc54278e864bdaa12c3670886100a9edc68927b5508e3f387fca84301f41a9541f887e0aac204541d88c2151a275c4c909d5506e3ab87a6834b111c0d25419a55e1002a0bc367087e4f32a0ac26707a1504e08e8152a823172444c88bea81f1c2c3298592a79b0aac9e69306a81b0a942118400a81724ac48e87a90f4e1914380878a972b2e6c2878b94a8131d9c22187b4a80f19bc20450fb853a43eaa02c4391711500e350879ea8030d9c39a49ed93da16440e685c0a7ff1d5c9e353fda7de2c7a9f9c8bb1172486449593f2a7f708cc2f353f9846a1d242f353f782f64f7a9fac43b0f4d4fce21c87a90f4e195438683f6a7df10ec9f753f1881e24229f7c6b70f514ee69dc878aa21f1d0c3c74e6b8e9e1e7a3d7c7af221e1e7a4f6ce6b171205ec4f685950a722f924f6c9ed1856476445f8c0f17a6171428785af177d243e3b386c5121d4fb63ac88f8a7d70da413450a1886a0a7485049ed8f121f1c4f653e985420b9a9f2c2a1064945b63a8873493e30a8433d49ed9cd61d9c4f889ed17ca2e2429c817b0b2a22dc45d883b1122205c9f487b50d8a2f4c58f843522da4f929f4c17b17ca14e42ca88bb102e22dc448883b13da27c4219844d22da2c7c9f28bd2a7cf03a405b53e5853a05ec26586b9018e46a40f1850b060a4c2e0f2830701e21294137833d02b24c2a9f0c17b07e939ae9f083670ece110c9268783278227bc6158be5181e1e6c3ca8539080610049578c2902ee16145fa873d0b2a1d6c45a91d9114222ac45f85af036a152c2ab85c50b922efc27081d71cd54f861b3844317ca1d0c9f0891323b24f8e9438bd2a7c31e3c3c5840b0d1e10041528adea783110c1b3876727821ed29dcc68d27714f7e29c8594a7bb1b1422387baa7b711b42f453d984920e925adc68d16b6107c1b0867d0d1a1a1c3478aeb18a2092489f53d7883e458a9eac41f27694f4e1b092af22c54f4626586b90a154f3e38292daa79b06dc20453cb899248329e4c52f0b2d4bf63a892fca78f1e2c8c187a6a78b1d442f953c38cae164a9e0c66f277f10240db8400a77b0264019519f8d1e1e2a5b2c7450e862d92884d109233d4eee12485f4a7731a3c57553b78362101a9dac36108054ece3ea87a6a38f1ae48e344f989f219ea9d8c32b060b031c35c8304a75f073c0e98f70a75b191c3c553ab90c61fec09553a98e721d0c65053a78fb2244a9d2c0f123e747cc10d53a3810e020c2c753a1a2de48329cfc0c70d724a4a9cec5370aad4e6e39c92daa40f19e417351a98996031c35c8508a21f197c333910e8f5f1c6439087b50cde10020d2c6c50556443a0d1c1a503460ffc90347ad8f5e1eb48d49152a73305cc9cbc58f010208929cac64f0f454e4e8b78596a72301f4299538f86c20e8298ac42326294e367c081d51dd54df635a88c70a1e4df4949538b8ff21f5a9c4c2490d3e17ea9c3c74325b645bc8d1538585360d641fa53838a6e152a9c0c75f0f4e44642e4537f854a10029bec1d90b954dee1b08734a6f31d0c3c79377922a17229bac8a1119e23e42a683750ee54dce256827f247348e42905371917224ac3d3536f924a1f3c3c5536d8d0e1d043c5536b814603729b4c2a522c54d9e11f82e2a6a714e49a953658e861d7c9b1d3590b914d8622e8478a6bf1d8c36087b2a6bb44242c9864b0ca61e2c8c187a2a6b71d2c47c53538e864bcc8848593124a4d4a9acc8c1117e1f3c87c93578f1619143d15355a1f2164c9a9c6530f454d4623686890e8e14dc2a588a3113a49ac44c85e50aaa4d3e30984830c114d3645c8594a697460c3c65349845e092a9a3c8a512394d1622c8496a6874b6c28792cba59624729a0c1cf0aad4cfe34487470a6e11b42a584e7110e228a994c8af11cd4c3e39c875b261e43f424188b52652182299ec73b0a764c8299dc6c10ec6184430482870c854ce60e78f7481a30ab40688324a66f06d40844ffba0063fec2808eb8a66b21bc2385333917224ac9005331a366164a997c74325b54cb688d932b8ede229e4538902a653233c309876e88ef1a7423b85f2a64f23dc492532587a60e7a991c8b911cd4bae34d92eaa64311b497f531f8142035298ec7cf12094c6e0ba858ea6330a4c31e53178e76185c3b85315854a101a90bd2f3242d4c4e20f840691bb1ce497989050ee5156e265853b11ae23748d98893115e166428581db0ab54c46035883104ad4c3e29d90fd261b155445588b4a6172114035530984e61f6a983c2ab08014c1605080dca60701ac422833aa603185c928c68924a14bfe94a91a2a5fb09241cf52fb924a46cc8d152f9a2de1e3297bc68f0f194bd613f8271122d4bce8d987cf225d4bc623685370e8e152a977c7c90fdd4bb60a188030f994bae3a685f2a5d302848ff52e78142035a972c6c523cd4b8e1ac83f6a25344a42e452e18bca4b7e2a592dd914a234a96dc68d0f154b668b7878e9247143c49152d78e724b5634692c925a745bc3c552d181f6036a967c1d10b95) (q (ReplayFast.packedGroup 6 0x4be09787d6ab7b03a40788ce4a93f0134a4f55b9ab66349c6f38ce51b32057425580e92b7156ee0ae95b9809a09ccadbc7db0fae1f94a43c7f9290d04be3fc812eab6b13ec23f55b3807200f469155b181f20c441a952b780724adaad7c3972b2556b6026804919f156ae04c80d8866f1b3c19b55a9ab5236c41378d9cab5309f41398d8eab4f05d4259858eab4b1bc498c55a391ca21741fa55a180fe01f41ef4ca1810a021c1ef4c9b8bae17646508c950c2a326aacfc615184556762eb85d917ce2f8430b8be296ef18545bb559b81c2459aacccb47169e11b45a155979032200c09f55958bae1764149863f010a0f7aac9c5d70bba55c2ac8cdc11b7a138466d558f8bc6359aac6c159028134f6027804b1a79562e077925aab131c9439785d90bb612642bf5587898218faac2c7b10f89560e2eb85dd051a093a970c68908da4b82ac0c53b0b2955fe2eb85db08f955f603a807f0202041c8a2433785ee0cdaabdd247015d55e627a84b708f555de6bc85e31b7955d6080852aaae720a43e655718516093aab7c7490bc60e1aab6c3430ded0fc645d921907e155ae3de91e8aad312fc3789567820e14c2ab2c199032a00caab1c6a90eae46329ddc7512775048e09181a68c0f12d4303555b8096556c74c5561873a5554aafc69f0be5181e1438606aabb116423e555b809e3b8c776955982d2159c2bbc4b30b1515be2b785770e69555e3fc812a877b45841de516982c645a2aaac22b0495514629d9450aaa70db41578400aaa317ec14685f2aa9f1a7423a85faa9af1a8c17450698e76535a732ce65205e0afc834554d81fe041c27e554b8dd61b8c33d5549aa8e101a8d7c733235d551e33c82af056243daaa2c53b0b31550e22190f2aa830a4c0b883deaa7f5324481553d8f7a53d2a9dc28b04a554e6016824eaa030a0ca80553784021702a9ac695084239aaa99c9030ee554c63af853b26b954be9a587a28dff14eca9546fd8dfe197c37e511b8ba2446aa96c16502a554ae3c59529a2de4a8aa93c8b1254554963ad95238f164c743b755218ece5002967c51509961aac340878b1236244c48e889123b21f4428492cf0b2d547e2d987baaa3b53f4368532d8d56174430e932caa37246c46f86d0a35f16a426c91aeaa3314f42bc52538fb6494aa8bc4c70a0954568ea81a10cf21022a89c6250edd50063c39400aa23249c467876eaa1f134c8cd550d8f7a1e7aa85c289069554260758335015e491c41f5507a9aa1dbaa82c76f114e1802a81c36502320e92a80c107069553fe3b894fd919e23baa7dc367080153e6273850d0de953de31886bb0de953d635e91e6a9e723943ef54f1a7fa4632a77d26b116d234e44488d2a9db0a3412954eb89761202a74d2a3117224743c854e78f061d9ca4454e58d521a0c28c86d0a9c70a6c1f754e18c260cac36954df8ed61cd2992c929124e49ac46785e70ee208cc99254dd8e520e7aa66d4cd1251536e124869f05c5232646488eca9b318942f394d50ee1535e31285e4a9ab232448253fba4d64feaa69c105044953461b281330741533e17582e7047e0a9c01954cd91be1b4aa65c13922bd532687c87a2a98f1d14207878ca7771a7c9dd53d38f0e4f4aa62c7430f15530e2278152a9830bfc12b54bf86fe08da08fc121023e1cd2a5ec48d0feb21fc3fa54bb8cbe19b427e54b9802211c2a5bc36d055e101aa5ac12b07b2214c3ff54b3900620a409f8257039a52c617680d4a95f0e5c09b54ad898218fc2fd864129571a4c31f54a98ea217eaa53c6c10f750cde0358845066d5296041858ca383041c29950eda38243b2a51c1010a6150860419420a94304fc0078256a93f09cc8c0549d896a12723dcc6c508a21ee2a4dc6a313e143be36790eea933071417451958d024652a4bc4a70fb552560438352907b1db40a8883d23a5524e3b586c304ce182aa48c6650cf20b8a1e7c2770076012c0ad9166878f0f3c39483c6a91f13ec23c545981ea5162a46c1230e69522e086812ca9130d7c39a4069845e093a033c5ed049d018e033806300d208dc41387ff0fd2521e0958009015d520603380630016003ca40548587720eb439a43bd877a1cd2a41c7e5015d52060579423025951fe00480b0a8fb20a4410547b904e1ffaa36c08d28d951e692387eea86704aca198140a8ef01f4295547586d600caa39c08d019951c6a2387f0a8db032ca3687eea8df044c0c18141100e2042a36d247016151ae04780af030620343f05469813203d406b54678e621c941e647a58efe519c472885d12521e92a33c7090e2651968c69463a2220fbaa30c289049d46568ca878aa8bf0a2c126545d83ee516e0819140a4b349645ab8ae3081a2e32a2cc0990185515e29e857ca8ab22bc4864b678e8e1d2439d8b66a8a72b842088b8aa8a31d6c2aa5137a26e2422a27c7d91205513638683eea897044c09f5449812a032aa23c807027d3c2e01c803d00763c2aa22c26f04b5510e3b58610a8831adc14e8920a87f03e4188926922d550f63ae91cd23422402a15c7330af94ff64678926a75308a411b536f85a609325b2cd2d0702362a5adc31101f20d2a4f6d42b0b5616b42cf89ed16b630ac5b2936f122643e4a0b93fca6df4b6c5df4b5b86e20d8420f8407055630ac5ad93a926de4ff24f6c9ed185950ee3c38367223d) (ReplayFast.packedGroup 6 0x55c09f441981661a8438e842f0ce657543cf87250cd21cbc39882b50f121e043f488670832359417482e70512572c1b884e5035a06f408189931a364502272c37109c935960da81c11a8d10663f287fb01661a8421787891b3a070405c81c51ac6345c08784191ac2266e1be815f025510660bb86732baa1064ac9899b05c5106668b810f1ac61fa443387e50ff60ad41b8841902560f9c0ab8d65076234ca6ced1d102ee1fa443380b30d421c7421786732baa1e7c39286690e5e1cc415a878105d20b9c66989930512572c0de817102060dc46ce51d182ee1fa443386a10e3a10bc33995d50f3e1c94334872f0e620ad43c080ad05d20b9c14495cb06e2264c1cb81cb02e2040c6cec2251a37346c6c8c34308961f1492687bb03e207d49584d1b820605c411287e910ce1c9439787310bb2177438e87890f0209a462b8c9907624ac4039858f0835344e0ab810d027d106e20d8dce9937296c8e68a6499331c9439883d1249a05349554c578e4a1cc40f981ed07a1264e3508673085e0b9c17495cb06e21c7439880b3056a1e241d081bd09cb106c6b140b38bae1a8438e842f0b5e176c23f85ad0ce657543cf85d90bba0ad43c48d131a3a264c17482892b9613940d88397026602cc6e98d4d1b9233746dd803d095603a4ae7816104fe1f943ed804d008e3644955830f04d102ce350842f0ce6264c1748d132b961e2438e879f0b5e16b414484e503620dc42eb85db08fe0ad40598d4f19c203a4047841b015e2dbe3f3886481671e2415a842f1a2617642eb86a10e3a1e7c68e867313260ba414495cb0b5e16b427281b1072e315c1b885db08fe2dbc379841b10c6219442787e7016633446a880e909c202da059c0b302c209fc1ec40b399b65644074808f0165315eae88d5689cb0dc42ec85d71a3a08542ed847f0e621c7415a81cb074205dc2728c571932326c6708b6f96de175c2ec8d1a9937175c2ed847f0bb2326c6918b6f1a37306c60c8cc58c3a305a64dcc9b1989331e1d88d3a998b057407480af00124eaa64ccceb1bda03a464d80b709c214a47004c578bb2175c68e85dd056a1bcc1a1899704d2315c6758ded1c0203a42708cc498af56ccadc80f11932315c6c995bb1a45315e0788c9909c2315a64ccccd19ae057464c4c5781e2315c6668cc5816e326eaee87e898af17640ae8c5719ae326602682732bc9315e05b87e50ff621b409580030022460423886290c36315a272c5d90bae34742ed847f0bba0ad46e98d211b923374255815d01d2139437983431b9609a4270949f1b2113962eb85db08fe372419585d916de139464c8c4f09c2372c6e784bd238132662eb85db08fe37245b7861d18a213846e78dcb18bb05d42a4c4bd0b1d13965b785d70bb2326c6628cb118a6331c2a486a70992166427084e523a12dbe2ec8b6f193611b462e8c558c2a315a5b7c6250c2e31542368c98932717642eb86a10e3a10bc3cf8d131a3a16bc2ed847f0ce6575439882b50f1206d405c81c505a60e944c98d1b13362dbcae28d9d1ba637245b685e31af52db62eb85d916d93676ae2871d0e620e94ae9810b131246725b7c5d70bb236ec6e28d792aee0e045b6cb6d16e218745b74d1b8bae176c23f8d230e3a1cc41d2899b1a3e5714acc499b8e5e1cc414783df00de059c093919c93271c74398842f1a260b4c35081c5074a06d42ec85d70f3e34742d786730bba0ad43c483470de63fd44c9815502c205741ef8d1e9327175c2ed847f132e49f4ad989931a3234b46918d1b247a349a4c9c5d70bb611fc4cb927d256e1c7439883a52bb657640268993070235d24cbd5bf1bda12a470049938bae1764026899b1326265c30b8d9ca4fb570c93e8d8aabb7175c2ed847f01e2360c6f383812b315766ad9806b22ce209c3fe95d9070204ac0078236abb31c7439883a51a92043cae98d7907be05d46c353a987024ea295bd5b31ba635ec6908dc91b22372cae195bf02ba48f62f1804d045203c491e4d1d8dde18e2689c5d70d421c7421785af0bb611fc33995d50cd21cbc39885d9056a1e2417382e3036a02f405c81c52b66576c68986392b060a343648371074218fc03984a10982467408581270762053419080d52b5a34e468e8da51a423644077826f256d34e60ae8d289a3b578468d8d1d1a5709bcac54d13abb234e4ad48d132bc63714696828b2bc1344e0ac815d1a52344c2c285651a55578ead995e31a3e348c68d8d1d2b2612ac02680ef06e257963ed88630835578eaf0808701060a2c2c78dc2abc3175c2ee824f06e257849d5810f021a34c2af0c053233a042c9d555df8ffe5776433841aabb719ccaea872f0e62175c38e8055073a46741d083b5024d34e6ad98dd31b4a36ec6a68d211b9209f4077959302ba043c255837102561ff48b3804d009636441da8d38abb31cc42eb85dd0e3a0f4c1d0824f1f1e021c041919d0b1e042c6e7816107a6571c20d88630ff604ac69455d781ea026406a55d5808600fc17455d382ba57149d5d3ab083557466e987310bae177438e8371073e106c9b7886519d61f9cae7c0e92b9b023c05755cb8bae1774a3055c982de163aae3cdc31b9e0df46944b7783ea0ca25bacb7716e95716ae28d2106f63462ae2c37d06fe35eaae1c27904e635d2ae0c03d007635f2adfc4ad0956379a91dc2292475)))) (q (q (ReplayFast.packedGroup 6 0x518635194d728c20b9ab61c77b0d6e0a7421b88e510ba22dc1fb96c18e2a1662a7fd4ff0da55afe0c885a8906f104c14c8331222a0b1441b891ea6974d2c8c656bda98e48549f854e386b21034a7154198f0e50620d1c787034546462649190ad6f1decb5b55bb84e656ea1c7c16d071d52d60af94b4a55f1e1c95752b380ae4aca8bac4c922e944163bf9104aa9f10a4aa756bb8e864e0a193c1db064d49260899248ac7f09ccb1f564b81ce592aa6fd1c329bd59c63ab9670a95b0a4ca5652ff8a724bfa990c747264145163309144a487014c92155d182be5742af4c0e72bd145b62eb916ca75309b49d4546d81c251b2a5fc277297d4c5e3ac9316ad3f1d8cb4f5693851a5a4a8fec4bf23f9019e1468066abdf12ecaf7548f8972523aabec6612af941a633f90688837198420d54af82da52ba88dc6b1223553de34994f6a8e70384a39536f85124dba97ac75d25e9245e3ae8916920f055c48349018eba240247fc76511fd23f614188fc91ab1af446a48cd851e2332488c7671221556e024955aaabb12bcaae55ab81ea56aab5cc4b92afd529e3b194a6a7131d449c4529f89624a7a1d3c4af074d45660219158ad6f174488091cc9d9f075476756b5888653eab43c3652d0d5ace8d6921f0326101ab58c75b11f15abe3de913cad5b0d0c9f456aba432247c3c756a98446088404456a7a25a0fbaaa7c751049223a4aa782a7054600cc1b28133074939ae2158e6aad4b588430456a38c8a1934a3256a1818e1ae421d918d125220ec44883070cb6142ab4fc5b9294d47de87a826723ed48c61479230ad3b0a24125569b8522190ab4cc20525a14f1612593c50499527e1148238a57303e406c949f25710c6e156831b25715a5e07d969583fe4b9ab49c5ef049d5a4634c86f8ad1f03e498f5481a902018ab46c1d127555a2e32f866f05c55a2607d80d8a2770a4489d40a78152029c33d51fd8de247f2b43c36300655a16018824cad0703ec295524382ca490ab40c76524ed4dee3c3937aacff4c548a9967d832e064c8ce567b81f245aab3cc4c709cd59de3b9870b0a95579e2ed85d90e5e1c942bc947189621262193d5e7022651c218fc3270cde0c7ab3ac44127a959ce1b39306a65b1d8499656718e7254bab37c2a70155434e77590dd0a02434ab36c6bb0c1159ae2458617227159a62db87b6accf060c40687f6a917055ca4556658ae6054ab31d2472c35598634985f4acbf00bc24b565d810601fc112548d824a5232b2dc08d2cb558fe17f963eacb7038405855f389ba57cab2cc36b024d595e167867aacab08a412b565389660222af4c0952bd1594601b964f81e257d60ac95f4ac9b1374b0d564b83be57a2b24c20528d1591eb1b81caac8b1b24294564381f6035ab20c7b10b8158fe2ff825aac7b12cc0b992ccac77023c07692552c3956461bf959085d705cc2c742e185c2199c17556398982163ab1bc4f72ae958d626e9574a9bf00b4134836b29bd58ce0ba95fcac6312ec23e562f896a126ab16c0f701ad58ae0e282e6aabf092caaf824eac5305d4b13c4c10b15589625a8496ab2f565c10d5557aaae21e2b03d6070255588e38c83b9074145b61af916cac4311642578478ac3f12e42c3561d81da1384058561b811e02c2924c159039e49240a0561985260222b0bc17301ee0892b0ac1730449584e429880aac2307ac112560f811a0384065560d839a0892b05c11f02a5582609696078ff2581640d821aac070eec1e18734ac030ecc1d48734abff1d9c3db55fd85260f7aafdc4bd0b19525e0279496abf3006401080888733005c00f8088871b0e641c68734abc707ecaf15487a48e521aafbc07d0102163aafac04b039e47caaf9c4bd020a14aa1cdc2930c7d0e3e09b838f07361cd204ec09d013e19eaaf1c5652bc557c625e81690aca161aaf7c5ef08f557b617f80c8aaab0a04aaa55eb903a086aaf4c5010195579e0ed94488fbb00e43ee55e583fa4c7aaf1c169282511be2518457091a11bcaf0c86f10f157763ad85370e7a1dcc48188990ab1576e22e847eabb316c40db913c86170c2c18a867aaba707eca0955d1821e0dfc09555c584e20f62ae1c1690aca054aadfc06b10a60f62addc04d094e17fc03595b990620962ad9c08100fe11f4018824eab3b15b40908152ab2309dc1ec5135810244d211dc26d045208eaabbc293051617d2a4fc0a3061603629a2c4af268944ee083913aa757025406452b78e9e1d34127523d8142467220dc6730835474629c95269b3b57146bc8dbb0702347a6c8c0e31a0d359625094a3132d139608793aa88370ba4ae582e688331b3c6b540b38d421c74217879f0ce6175c2ed82b50b5e11fc05984190836359c27281c51ac91396059842f08361064350871d0b5e1e7c27285d70bb611fc6b38673056a06d46b2c2e719a6346c6b586f3238212f46b64d1b89c203b405b44e5883610bc0e580b901661a8433995d50e5e1cc46b684e5024e46744c9c0730fd301bc2c744e58b0a014c0a7919c88371a8438e842f0b5e19ccaea879f0e4a19a439787310bae17642ee82b50f121e040d681c1037a0ba417382891a3a572c0818371074245040b881cd1b2209a462b8c9907624ac4039858f0836218c40384e51a2a344c69844e58bae176c23f8e0d09ca56744da846d13c913966918d3b021e) (q (ReplayFast.packedGroup 6 0x603ac13c7650b661edaa4ac081292959a63b3844f2cd160962dc87b6a5a74b4c94358238b7a43aa8f3c5b323cd6086227981f8ece1ed2c0ec767089e49dab96c5b708920684b96581b8c621be28ebc7650b72475ac0cc19b08864f52a65c8cf1156532ac0bc4293029532ebba83d32996155ac08c8cf11561d6cc0857f590c24f7a635c361083e5fd2556caad301a31aac0ac34330270a848ed5811a3e25dd4c04c139301159fe2148361054a59fc474823f2d65603e22790f2b01b113cc05c5b921e560261e9915eb00f082c3d8820ca25344a49435435821a055ca1a57dd88425f72c02c3d3247d600e89493deb00314548e857ff884e59cabfec4272ff70a94b5a57f9865608cc17057f7854223a2a6cd63909825362bfac447260d5fce1af813507ba0e82bf8c6c10c115fbe3ad944f2ef127c635080b313e15fb625c8480afd71ae4899d1332cf15f563b286c52fa95fa646f88c4afcf14d4bc257e58e9a1a6c2fd52df8e7a5dc431292df24d61c2c485876eafab16e4bea57e38a1e5f8645891a2afbf011402185fa8487090cba257dd888e5b8abedc4492f814b7e39e846d25be5dc2becc44924415f5e36297d588a21eea91fc73d1142233c3bb87730c261c2c91f85f2afa70b840e28186a64314e499057d199424c6abe7c2a127ca5c2ca34822b05c95f362e886b109962392be5c14f0a82049abe4c63129254fb62e893ecaf8f5de4bd7d7af0a9549163b69244aed70924a54976b27b14abe3b692ae912f04ac3fd8896af8b059c8fc57c3a7761bbc25d57c1831e4f52bdfd16f26d95ef61b297bb8ce21cd21b2c36306c95ee621492fcaec35a1c39a54e18e861de429b976084c7098ca7057b78d3a13f2bdac5e308e14c4e1b09312af6712b43ed57b183425bc2bd7c61308ce17ca202c44508095eb60af854caf57131c47257a98d722392bd3c05500ae1842417c257105e2022bd2c805101e0602bd1c4c909d15e860cd96d4af3f0d9c204579d84560f32bcdc22b04d15e66353861d0eb2180aa8cc7652a315e5e2219368af2b1a7c2fb524ba4960872a1ad435027d5e4e087812aaf2300e401e854eaf1f225c4368470af1b18743ac8770af171a742fb540786ce110ca039542ae07110cb81578982f65cc2bb0c5d12ec14b7628896788bd34b742f4578788965052bc2c1290a9913ae46984eaaf07152c45288e6af03174435888e4aeff14f439a55778d6246fa25dc4290ea24e249dd824927b24bf4abb84bb05c202f48ad577d82a2083abbdc03108ea5bd2bbcc73d2ed15ddeaaa836923a55dd639e971eaee71aacbb3577188da41a2bb7c26707915db63b5826707995bbea4996ef21e95dae23381290a9d5da63ad876ea9b3020c32148d18d0a08d431294d90bce1c3446857678a221b42bb2c6ab0c4a19fc236851120d2232646486d0aec7195c47c57618ec223e2bafc25507a60f22b6cc3632db15d7629c86ad053a1dfc341972b2e721c243899758aeb71b043b1860aae0309541e99700aeb31dfc45a88bb11f2486432c83f6aeaf12e423c455b8916156c88d5729aa9e5ca2baad54f2e955ce62649738adb30a8cb6c57538cca19e417440b5811e02d2ba8c45d2e8d5ca62eb869f27125ca4ba3574f808600fc170574d8d8a11348795745a9525d142fa574ba7124eec8b6845d2e895d263ad8556ae8f4e249dd9745897611e2ba1c02f034d5d06a4681a6a7b31d449ec542d888a50b28a5c697229557f60b395fcae7f1da493a573d810601f41a5573b81fe030ab9cd17d2e555cde0d782e8ae6b0c14b9891b310713db634888e49ecf0a3c1a5445b88b6136a76acf6d03aa3b52767cfe31d9e3d9ab99c38120454da620e9368ae6314e42658598a3cb1aac8f2572faa8e46bc203572d881219bc33c87bb0e4e16a2b95c5392e55536633f94d8ae5713242cc572988b619eab93c4b908f95c9635686d28487090c0195673887e59cab91d6f52e0a11e2b90c45b08f15c7e3ad8772ae3b015c24a8032ae370a1413457198cda16a2b8bc16902a550563b59414ae2b14e42cc571380a601441095711820e0d52b87c4630a8d5c36a2a876eae170c848ff8328ae13035c18f5551aaa219042f9570782ea0f1ab82d6f5010e12ec12585f4ae0753ec33790f2ae031d64353861d0c06229c3b856ff8efa14e447b51c5a38a442e2fa910b0bf55bf619496fb81f20d52b7cc73d26595bde0c796f0adeb17ecaa8824aade7063ca0f56f186ce110420454cd855611142045331a33214ec9988924a7f7189439d867f299a558c195892927f60b8ab77c293096a190ab76c6990df50c0635d86f9060249d2a6ec71929b94d9e1519366add7099cb6383d1079200bcb74c16702a55b9e133876b29260f2430983d30ee15386361832129c2182ab72c6130da55b8e1559162aa930684aa456e1a60a03740518406adbf04540a956dd8d7e0d0c34c86f705c6184c11991b18d0e1d042f343658e660d948d885a8adb70994118539389924e4c9b656d9847e08c2b6bc18f2dab0d8498a56d38d320a9417156d1853a1accad156cf8d2a235438c879eab471dfcad156cd8526190aa66c6a90cfe558c31294cca813502433796b4a4271b0ca4982670c26484ab53d34b12261954b5356cb854a53eab64c2a10d3219eab63d0f52c4a524ab62d11523064fbaa6bc367080d) (ReplayFast.packedGroup 6 0x49de45b916d89965ea2197c32f1825383e8a48144876f14e41db4d0981e22ab613f91f2865f0cbc39e8aad1c1e10cc684843f182a2c643ab92769a13383c197916d0e7a30543ab8d0908662e0c5498b4d0896103c1ac8b192d465102684c7570e7a2e0c6848b4ca7f719bc173516d9c1e2ab4197873d182a1d5c8b684331526112c58c92778d6e463449287cf2da145b619781cd22da154c2c285c30f8243aa8b6c1cd065e2ab47078c150eae56ec49287cf0e7a4b6c60a84330f0a2e0c5f78453177249dc29e876d15b245b4214981705421a8c60593fb181d56eeba48bcc9c1f2ab4add8e0f30560d9c0cd96c9169a2b64a0f868f08262c6435b96708be71a4c2f956a78d320b92707d6c52d4e1614add8757155a0cbcbb58bef0a6e1de439e8b830f822a4c70781910b563ef45dc83eb274e4b6abb5d6a7065e16143e090baad8b56ec556976b06ce066cb6496c4aed75a9cadd832f0b0a2e0c3e0843921755b7e23a8464ad4f56ec55696df2d4e0d9c0cd96c915265b169ea941f15b22d34b628b188333066426c85a8aeab0984b8557498d6a1e8a48bc617122d5a9e55696df2b761d5c39e8b832d4e2a4ab6fd1770b6a51d40c8815130a55a9e21c85ab17721a349e355bb865e3052ad3c629296955de13f94b4a9c31a6417354cb8ba255da902c41105361a3c9024d098872103c1ac96a32d4e531a556c32f17fa30543ab9352865f304c1978443155a615cb6f85851526110c5e6877906ce066cb649819283e10242d58ad9169a2c649b58bb90d1e44540638d09098e471c48d4cbda8aa22d2556c32f08860d9ca06873d17fa2f3456c868f25a519262be95a70b050d6e3128cbc865f1cf45568649086611345c18c1316320cbc4848b4c865f113458c844f1526304c21994cb17de14dc4ee89d713b21d9c3c18bcd0d720cbc56c9755181659ac60686c128aa5efa197c6b9018e1d6c29b829d082249dc48d8919122620ec45588cf225a0c1418397490aaa5dd4bbc83ef065e056c1ad95baa997113458c829d089e2a4c21987670f0614f48b68c0b26da246c5e6883b0e7a031c35c94cb060e184c312861704aa303c93a8c0ca99749ac92894e08c932ab4a65976b0c9151563ad85371156233c2aa934f2ef145168b481ca9b9b184ca2a855498ef1cf429b875b1b9a23e2324c5850e7a2e0c60996df17de2d3454985370eb6103c1ac8c77228a2c6421a86492d7931de5c18b4d06b2304c207877f15b210c463b9276a9972ab4bb587670e7a304c5f785370eb6532c48c96d1a5b653862d58bb8a4ef1044a134aad8ece1e0c39e9867155a10cc2268b8313b227746098bfd163224245a6975524ed24262078908a4ef304c605986526d931de6e693a6955b31dc55687670e7a2e0c6098bfd169a2fbc29c92f3081e0d643ad88a9120a1e3c2aa876f1232120c30994e12fe23032556cc770e7a2ab4c39986d0e7a31dc5569276a5b305ec3c990faa4ef2e0c6098bfd181e1f1c5a68a93179a3034340890f081e0d640bd84cb0ba25b4458c4aad8aa61af45c18c1317fa2d34556840f25b131dec338c7724ee61b4c3b5879a2de4f7aa2ad4552ef161dec338c7724ee61d639e8c0f17de30349968bccb0231d9c3db52778ece0d7c926869924ee304c5fe8bef2f86604460597bf92324db263bd8672f7e61b463b58738ece16e43db4c7798ee304a657c67f11c931dec3397bf0ece0d7c39e8c0f0d022ff49798caf0f16235c1e989130792476412a8c76b0e311fc26157bf8aa61d9c1af924d0d7a1a6493b8b8318262ff4be18aad2f7e302a63bd79918ed61be89693e0b0db1f1c90e4caf8d021cf43c589191226233c8ec978d195e31de9438c76b0d710d4b5e5869a38e22da556d3df250e05ec556586797062b646098bfd0822509cc32c91323b2618e9438bcca1f710d487d56c983364c528a2c78505421b14487974d089a60a43e3922925020d0ca34832104ba45142ce96c8a8eb1db429e81510b6a15f297ec5b32e9912ee1b4947488e710a41af974b25fa4e249dd869f2e8e1d44bef876b07b60f742398641004a02241a484baadbb0a84b6e58618d325d3422682a1068648a42db946905cd53aea758481096e1be2c2fc67909ae1364aea8032b0bb1d9439a48f5a42a23d2121d7df0485616e3e387b2b09f06dc2d447b78f6e613c3dd58598a7a16cc2d4585788865daac2ac04300820e92c29c20f09660baac28c6c52a3f1d94a8f56df8b6e5b7cb34584f8d7a1f1abb5d8270b665b7e3e386bd21e55b0e0b196dea5f74bec3d353e58d764f928d5d1ab23455a9634f976a87d31dec14e86b72d861e941f494f2a7cb18c4b5285f286370d7c3a7869506360d0c150962b07410ede0bd93f30b290c6e05986950f02112c1a186bf13e20a849f2832106360edc26d84630e6953e6344846d09921af434a91a3116e49ac44394f924a16136a758481096e1bd2a7cc61329f1612e45c91a2b0930684a6653c391f246cc9e15847884e477ac22c44b2dcd610e3b59274b083401c7c181cf1f7960fe1408268b07b112c8af583b8f0a1afc8a648a78c2e4c5c4538916ad57107cb394909ad5624228f0c6bf23c159d60c79674b0731afcb6458378972163ac1ac57d0af614fc24c5833ab560832c18c283069560be2e884cb2aed60b6156971cb057066c9ea58298b6e))) (q (ReplayFast.packedGroup 6 0x4f6ac12c765304927c63c089f0a4a31d1c92856db86d25b6a9fcc68b27f15b3e3de96ce8f5b1e1c3d653258e764c929bac73f26e961a630b9869262d62c634b86f6b15f10bcc0a54d58d16185c9fc94d5262d1f760ae87dcb15b1a24b3c58ab8e3255aac54c4bd0a555fc63b197f08cb322d445d88f9243219641fa58a788662352c52c647298d628e309988ab1430c34c18589f8b562eeac4ed1b311e561d639e88f730e91566027804b0ab120d645088cf10696216c42936cb1371a6cbef58998c4a622ab3cc46d2cf1625e31885f6b12b535493958858c2e6212899c4c7226559e62879678b12719fcc48c6252a2653f4c45551d8d4e1874a8e588f91821712c46d8811169622e35585150da1622635386d0b10f131c4715885a63a49cac41c0c105c15fae236850f098e0a74bf558818d361d3439e88a1119e5ebac3fc4670c264baac3ec5390e7a5bfcc3a551daa3a49cac3dcb53160e0cc4561486ba3b24a1a400c86b100204aac3bc27d2a1161d63ec8905113a5ebebd79272a89f173ca279512a8670434a195873853a0fba8f2c68323c961a6a6a9782b0cf0d0cb4858658b562d0ac31c7cf26d9116622c847a96ef07dc5bb556d8d321afcab658578e224b1ac29c5150da960b628c86830da9606e35a8f6caa2f143ca8b57ef8d76606abe3d3590b895efe19591daaf571a34bd557a98b9e1a243bf86b7053a2392bccc77f05361a14472578d8a2a1412a89c73b2a255e2628c85c4af071cec34485e69cd71a84735577785421afc1a18320aed71ad48c6576385420c8abaec6650cda1bda16ac2c905aa19ea306c6bb0c195ce631987690d76124c30457358b9e11b4bc1573189061412b80c0c71db920d639e8834adc3031c9e856d1854a0d2a121c75104855b1635d87690c621822b5bd18326d95a8e34c86f6aa331aeca2a5515ae3a1842a79c73d2871536e340878aa8cb1744359917ca74f173c9d3936c90ff163c2bf47df898a1f7a00ac87f00295106b519562a787131c368934f0a094cf634a874d27c94cce96d91832581098e1548262a60312fc29552fb853a56ea93dc2a129b549de2d995189edb131c7b64dcd8e7a4c0263bc1a10b6a46bca8a48fba66623ea1f4c1510eda1c7c39083e8981b1d5c8f54c0b8e9a17ecbbb96f493b71aa48cc49d98efa1e8c49393c31249275e39e85372fdd212e2ec88338c723862162c833058920d629b97c687130d641c447df82ee16a238bc6bb0ed65152387c7bd122111ce21b86b7053a51921f5c53d28750fa63249186865f1adc8d542c787d20b1c4ec8757065e2e0c2139673308e2c6454993f5124a46cc8d196d087d35e3419743d790f62142163c2c70b5a0cba1dbc8f9116a164a1c3c54d24f6164a18dc67906490b1e5fe82c7065e10cc4ec87570b5e4bec5dc42c797fa27643ab832f058e1aa42d791ab17710b1e5fe853913b6275c4ec8757065e1cf460786950b5e2ee4264831b081610bc216879d15b22d3414d8691058e0d646058387181a1dac9f243878ef60e1a18dcbfd065e16bc5dc84c90a7227643bd873d06362d341ac83b70b0a2fbc2c988b51142233c63b854d06fa5dd21dbcb4d06b214e44ec87570ef61cf41db8c0b0b9e23e445a9862876f0cbc4ec8757181e1a542d78bb90eda1d349f28c0d0d5e46aa18dcbfd065e16bc5dc84c9181e276418d8bef267a4cc460586b70d5e2c64be48c0c86370cbc60786950e9e1cf44ec875717fa16bc5dc84c90a721dec3c0876d06360edc60585cf11ee23e449288b5223a2f321dbcbb90ef611cc9f28ad9181a0a6c34883878ba21abca79431b8eda0cbc60786950e9e1cf44ec875717fa16bc5dc83b71526132429c87810e260e1c605868906362c6421b83e886372ee4344835f23a609540a88bfd09920c6ca0a8ad9181a0a6c35786170e1d0e1e3898bb909921dec23993e515b2303414d86910d5e5adc1f59738858f0d6414d87570ef6173c34582350fbe1c5c9358835109648649fc82c5058e0e1c1f786290c4e03ac1eb84372605232e89688ca93b30cbc60a978d065e1d9c4ec844f11aa303cb7098471706373458c829d179a1dfc39e8539099651042c285af181e2f345dc85290a22468c6fc9276a8832f34355877f089e1d9c0a8969f181a17443ac94412d8a53cab70c6832da151061af915f2e020f426e6c767065e113c46a97d51b99216e0bd877f21425d6442d97630b3133ee3a7842d0f3d27664ec844d16325104197978d08662a4c39e817b19f65d746074cfb82f60a7435e86950f7a2f34bc49735116e0cac44886fb0a1a46a24ecca930ece0cbc46a8c0f13b22c64bb58b8306ce50342138ad9069a50942d683310d0a05dc5fe877d16322a4c5e696e1018e132cb988cfb30d15dae58c88d5181e2a4c39e976b2f1b16b45fe576b886a05ecbaed75d2da316bc5dc56c586b22d324ecc767065e2354bff8b8313b237365f785370eb661d487a9493090637324ecc77f0d8a5d343b3832f11aa303c39e951f179a2ff426597890a721aac4ee89d9116e2244b628759181a099c87a91f70906125428584bb018a0ab419456c5916e237c45c88b513b25b141ab836906d6239c9f68647181a43d4c169212ad8b22d446788b711b65b9c60697992ebe5e32b51c92510b2538aaddc6b9098e46fa47ac41111ea509aa20c4431705) (q (ReplayFast.packedGroup 6 0x4d42623c91321f2246c44396792582311a586d903161a31e426798792516244c87c98ee961b31e4267987932064a2c48990f90d0e1cdc586928d16412c36c7c8b0d165e063c463843327a963e635b87a9086663e40c78b8ab20731e4c3c84cf0d0e640c5f394c5122643e4c828b2117165fae35b97eab20b640c5c58c79099e1a1c5f394c5123649ac205933f18961d3c20887c12dba2b82c81cbe7081659d463c84cf0d0e61e4a62891321f259ccc775901a3061ea2c7ec6872989234e469967887e710d41f95879a67e30c2bf5c4370f5151363d487a70caa513299fcc1118f22f9cc7e8bd530f2133c34387790b9e4cfc97e85ab16425fac5e0533fa67e2f52c7ed8fd180961e65ea8b8b31fa3014c3c933fb1fa30145f38c11099e2fdc2d5933f178163fe2db97d6b1fb2f5463c84cf0d0e1cdc9698be6b1f70a748b658f9a7aa2e2abacd7590b3144ce2368689226563de31f86fcb1e724a49f7454f8a7211b42a758bb821e0d74912509da13a40aa899c50f2265312e6258be6addf112c1f44c4b8e9e30bc2678c290cfe53146258c290d52244c87c87a30ebe2fdc6258c290d52244c87c87a9317610ccb7785b507d15bbe54d8433189648043a893ef16425bbc61158bbb1763012c78d36d099d63be59093ef153549be33f846d0992468c28c926eb1d31d7c9a958bb98f2133c3438c4b2e6346e45ea56078d521ea2625cbd5099e31e43438c4b0e6e2f9c9699606a5bb145496594c498f31d3c617455b8ec2156a625c74f185e2f9c625874f0f8d312e6148c31099e1d44625936d123a1f4448d888724d61a1c2948c79187232fe28a85c498f311b428c92512cf2430c30986152aba5fc463f4c4b9852133c3438c31189611b463c92dd0d5614442638885110221d444592510c26185465f97312fe15bbeb77976eaf7f246c9b656078b56301298ec5390d0e54aa882c10f117b0574b0344cf8ea2133c60d4855a3b244b488244cf899e1d445f0462fa63a5b9a311c919119e246c46d87590e6e1c8438c86032ebe1dc2267d8e90c46133c3ab862f0d02531448c88cf24e6184ca4988bc8c5f18bc3a88b1b31d2133c42a8737233e4cbc3a8875726a61c74c77485590aa22f2bc7c27f0b8a12b4c4f48bd8c5e63ca42ac4cf0eae246446792730c26524c311462f899e1adc16398e90eae188c2fe83710e6e4d8c3d19359124e24942e288cf0f9e49cc3b994c504fe12b40b086810c5e0f6445e8854a97310fcb398395872a5dba987c4b5051a190a636c7370e324c3ca2a864b3175133e26782c690db1a04a6244cf8ea263a42678bff0e6e52e45e744cfb1d2485cc78862318da4d7c29c98e90d821d443a783710e6e133c997910f298a102c32592f30b2620e446088b50b8a2284286854b0a9a119c0ae980f10da5e3c3e344cfb1d20dc439b84cea25f1b04c074c6db1d20dc439b921718da133e48991d9099d31b63a898e90c4663c463692f311821714286921710724e1c29c874f06e21cdc88794c5225e102c34088b51142152c2a6846702ba21b460c978f8cfa19349178a9517762f3cc0a80c1163613f421a86792f7e0c12636c6c10e3216e463694c50c964c3c5f84c6da42e4bcc46085c501e24e1c39b871912325e3ca2a851518d9133e29c92f3225e4f7c8d185931182246426785c51142152c2a684a9021e0574400c80108e161e62d998f6aaef246448988a1119e44b41fb87150e1a0d742a692732aee1dcab95d72b22de4cbabb7c7210e325dba9e8d287018e22dc44893d093c700e401e855093bf61e4a624623858e63a43a88371182e278c4ef98f9265e2eec31185ab17fd188e3ac88dd25e62304482862324e563e63ac875113be278c1b887371232247446787d124e61dcc311c6230c42627e2e485c502c203c4adf54b9a686627a436d3870a72443c8cf912f082a22d443188a10ff621b42a6854b025612a4a5c578f8a72246448988a123b2152c95190fd09521484267978eb1ef1c8438f841f0336101c33c85a884bb5ddc34c834304ba1bdc37d84bf0c7d63d634b91e0b1e71d4458d58f18ea2307ac77cadb18322ffcc1d8bbab1db15942c255238eb21a0430e9522b1d75cf48f658098e6e1c6445588cf0aae60243b9533189964cc2c74c7510e9e3072c73c4112ce16396602862517fd638e5f28be10c4a2f9a99fc50f098e4cfac70d1a329de4f6a9b1c7430eae4d8abfcc4b309351b5e340862523625fe436b540ba31e502c3d388b90e164b1aba0c0a72e81637e0818354b1bb0474c6dc0a1034d63662808f7eac3312fcb0c58d79de207547c353318d6a4cc248ac5150d02171448a878ab023113cc0855ff889e57fac6ac7570f45634e3d492f312496346382878ab19f1be437e86950f8148ee136923aa943201c41694a0b19b02340645149a292344a202c4230809632e01580292e4513ae928846d09d5632629c854ab18f184c2fb53238efa4b2429d9322880b0aac0c78404a43f1a5ca668731243e4782c62c1772625630e29d92a2b05f60bc48958c1a36249849b658bf918a1712c5ed2552b9d62ee48c878ab173132447258b7a316555430558b5881e2d62425c5d7109560be3be982ea3c31e1c8f057b589565ed2c59d2fd2d8d45363c2914caef71a74bbd514b8f0a452ab25c0952c955fbe34997eeaed71d7cbb553db8e8e) (ReplayFast.packedGroup 6 0x173c41d889131f64cfc1828307235219fc13785132b15078e0bd84cb03c620548d988592a8f166438a9224a4c31d6c24586b124c14d8e1ff954692e30e54c0c897098b74d8c569497197ba1d3c5f4839518d6133c2e7868716264db448d891323b22f1c3be84cb22da25c42cb452f8d5614ba1cac39518b62faab50c41115c955ce25a84988c031d643598600a67f173c99f48d38d12234c92854c98d325ab297dc77f25f531b629c867f12162414486926b11be46cc44f87d10bca179c2c985950a9a17142e4846b0ca6043c28f82170da604ac13a938a98bf5eb43bb4c5b98be133c6368917099e31b4a648395161a30dc62d8cc38eb26212159c22d0565328e2338c82990f5db42294c83839213f248bc91724a1317e58684cf0c4a0e546418c6d2992317c6518687265e246c4438c872cf20b1a641d4c9099e31b43438b0d0c2e0e54ab98c5b193e330ca62891b110e59e46415573aae60e545f555738ea21c6435d86130c125574a648c37099e11b4ab990c90b0a158486555738e9e1f02a64c5ab099e31b41ca8beb18124db49fbc91323b248e69438bd8a2ef03e4187983098db0e543a78c32986f0e545e289a39766133ca6486870d822c3439b91771346603461b49a393462a2261bd2d318da30da8bbc9a30d822edcc148a8893472c344d18a0d858e2eca4d1cbb30e6e532458684cf31fa246445089e3123a1f4448991d90d8245dc1b8871928aa17242e28219042e55ccaee86270c4a18a44d19239250e2eda4d1ca0d27ee268aaeed8fd123222844f1891d0fa2233c48d926b0d0e49cc2f291b10eee1c2c23582770a9a627c00194b4aae7133ca6498fd0d0e1de48bb9505294e2ec43efc43312362c3426785cf06e21cdc38f974d16f22c3c14e86b911ca1f7cabb55058b662ed2a64c74f178551d680294371dd545de3a7917717854d8e31286ad066246528bbc395178a133c5d9936308864db448991d922ee4f7a9b1c44330562eda8bbc17727a943c6a3a9177096643c2480c61712014d565e48bb126a711b499793472d75498630b9504a31f5dc448bd261265d14be3129766872b2c3429784cf0eae0e5435a8916872b0e545e34b3784ee46c21ebc6270b8a17240788520872b2c3429784cf0d0e0e5426e875706e21cdc59b8c0d0f461ad416394c526c624649ac85c5119e03c43b9876f02c2189c31483d907ae148259bc4cf2d6e14ba46cc7370e42236257ec7370e426112516d1d926a9284e2e78afd267e2cda297c3950b561d3c6038be9161a1d5c5eb92870a5e5d221cac74f072a133c58683710e6e2f5c5f48a13058d23668c383d30ee518be1339776872b0e5458684cf0c5e1d5c46c89170d6a1adcab948d98e6e133c58688d9188e18bc3ab8721145a112c8c7932f1232244c46790f92dce1e8c35a8bd0a31f112c3908bbd2ede099ca0a90f507a6474c09c84832bba2ed2516c8d9161a133c34387570e6e463c5878a2d16f1463e5868757265e244c87c87a30d6a1adc58848d9961a133c34387570e6e2df446c8b13145b10dc9e348d98c5e2c343ab87370e42112c46c8be32dce099c48191d321f22f6c9608bc6872b0e545d98bdd23762f1a1cac395161a133c34387570e6e1c846239353176e30045c0932f278e24642198437119e5b9c58b4395961a1d5c26783e1072a311c9a98bb718024cbc51689130d6e53221cacb0d0c5e1d5c5d98bdd0882463c46c83950f461adc58955738e42612458854b9a73630d2509c7570d6a1e8c493892b1142233c3e889e324e61dcc88686270c52284cc4f533f8d16471a623d6b72401236690088d9124d2c2e35d973f0c1209546234a2d970252e458b4917ad6e1e8a46cc8cf11b22c3426787210e32245cbaf931692ff131cbd4462f961a18bc1638737099e2c3463c897f0d0e1d5c5468439278d25fe5be874f17d225fc5464971852e6312317c62f161625c463c897f961a1d5c26787370d0e4db49e38913086610ec87c920116260e563909307072a2f8a4b8c62f1616107cb398971161a1d5c267874f06e21cdc99f87a7124e24ac45088cf0fa2278c93987730c4e18a4c4f804f009a25fcb508a2ca67f1d3c21d8b2292e32c343ab84cf06e21cdc390868731fa4d4c9e39359123210cc21d88a1119e60ac9e689e324e61dcc4b8978ea51b1d5c6068c8fa7fa544a623c4832d412c2e31784cf161624943e7936d188e31e63a78be898e355cc12d4c478c5e2c2c49587d1124a1f3c49384cf31fa311a625d493166d311e58684cf119e1d5c93986290c4e1cdc3b988a10e9e0dc44f189fd313d2c2e58687570e9e48043d187a727de5d24322843916fa2e34585891929892c2e5c388cf24e6184ca498b0a8c5f133c3a7862f124a1f3c54e8687298a2a32317cb0d0eae48043d187a70c8a1adc2198b0d0e9e1cdc3908a97153a2a3453a862f29892c3658696ab1716311c63c84cf30f2640c9458913225a43e4a2684391535311e63c84cf30f21a1cb988c050e9e31e46089879099e640c9458b0d18961afc48d888724d64cfc343871f0e3206442d58c470b5219942628c71191e30e4236925109ce184c28687c10de9323e48d88872cf22f02638cb0d18f2133cc3c99032516244c87c8c6725825bbc6474c47922643e42da8c4718ce4b046474c47922643e49008687188e31c463f8c390ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x47dca8f85c90432085caee86130c525fc43058483092615cc2b0915f17962c5c4e989d107a60e341ee91512686031c35c87db2cee268c28587e50bc602fc26680b11c990fa62678b0d08de330c1ca874f0e321edc2d98c0087af05e41818b0d08de0e5426783d707d2188c34398fd1986246c46f86270b6e2fb2313d0f3294e1af463798991955188e0bc83e906060e543a78719194e16dc3db43e987d20e522a8c75931250f5e0bc83d70e321d3c1ca87b70b662a3a1ebc303152105e618183950e9e110c227844d02f20f5c55e8a7715661d3c2378a87099e188c34485508c47173c31188812cf21542311d2fb0aa316ac55343d79516133c586846f19861a1cc7e891b110e59e41eb85ab15210c0623586270bc905e61808623072a1134221843306062f2c2678b0d08de63f448c88cf11420dc439b8b1116f60a74abb81790b562ec423689172cee569c2a84301899e2c34311846f31fa24743e8891b110e330c343839506060dc439b87192cf2171428685152bba184c18087df10f647a436b950490f72fd461086c123cd1f7e6018bb70daf1af48f74301899e1a1c2378b0d31fa246c44396791076330c1ca844d088610cc3a787190f8e1b5c5c08bb718021a5c58b86b9053a0c0236bc3950f62133c343846f31fa246c44396790ef2110c2d587de8c470e5422684430606133c3a78623180e2c8c5c686b9018e1dfc14e95470bc316ac5e143d7986e2a8a181c46f072a2c34267874f06e21cdc18183d70d0e4db496986d712310f5e226844f08862f5c29c9287116a2284bc88a9d13fa2c8c40a8b8c86072c342378395099e1d3c39b85e107ae1d6443d931d06062fe4b4f8c24860711bc586887b22524a1c8ec88bf0b8a03c445b883b0a721cdc2f088a10a9a0574267931d0a9611a423583d70eb25e4446788750b221d3c1b888970d722a749e880c7009e124443e887710a61f34314877704ee453cae285e70c9a0c0a44bc3950e9e1c646128b230f6e1c8438c91f70b7921ee2f0846f161a133c1b887370c461b5e29c88a10a9611ac2a6932126da485c979891302ba23048ec85c527be03c4087812b0ffa21ec29086252bb9188e3a78bd68bc311bc267874f116a246494393df31fa17840bb8ab302f64f545ce45e1872a1d3c63983e98b720fa21ebc46f0a721df42c88b0d072a133c3a783710e6e1c8438c88a1119e152cbc892730ee611ac30986170c520f4c1e585e107ae4c7494384cb116e476445f862311b232b45d38afd2f2e284a311c6d72fe2529c2b985bc87af1c8438c8b0d0e6e11bc467877307a60f2c26792730c2e184c3be85cf0a7223e4450854d0222544c1ca874f06e20f5c3118c731902052c0a797f12cca529a311cb0d0e9e236463945e1961a1cdc23788cf0ee6133c93986290c2e184c3be85cf0a7223e4450854d0222152c2f0846b2a265e443a783710c462f5c1ebc5390a9a057c99092f31182225c1eb46238e321c841e983cb08de1df41ca84cf0b9e1d3c1b88737263a4a1c45b91d931f622fc31186d72fe215cca5346d794d2627a311cc4b195911be1ca8b0d099e173c3a787370e3225c463c87790d0e11bc36b936d1236246448988cf23b2113c3db85b9156e2bdc63098fb2a562cc43858afd0c452bde1ca86d7089e31e42678b0d08de4db448c875b0a76602255bcb9731862e7a36bca8d18f2133c237936d122647644b88b7d241a132c5e3446f88de0e543a786d7039a2c9c5ee86bd156d1b5e39b8c7915ee1b5c5ee8bc712262bdcb5d8c79099e1a1c2e78b3316264bec5d94b3395ee2c3463c8bdf072a133c39b87210e32113497e96eb268630fc9308c44964f0e54c148bdc956f2adc3e3966895ef16ac5ee4aef8852620a311cc8d0c2e1ac43114601ae321eea237c46f17be31e458684cf0c4a1a1c4b8936d1236237cc458b9688df31e45868bdf099e1894343860126da246c46f988b122644b48ec87372a4a0e5423786c50e3a1c6c63097d5155205ec90693930cb6131461a852f29361044577460197be11bc63c8b0d099e189434387370c022c9c6318af7311623bc47688750f9e10a48d892db04665fdc6204b2797be0e5423786c518f22c3426786250d0e1c74593914d15de310c8c9988a964f2f7c63c8b0d099e189434387370dae246c46f988b178d1b5e96d8bb28c032f7c2378c79161a133c3128687072a1cdc208928b1236246446f88cf31165da463192fd18c114be0bd93e10e2a1652237cbdf0e6e133c586897118f214bc59986250d0e0e5436b936d1236246493588db11be233c834976917421b4428c8b271346311423786008daf316c2678b0d0dae31e262dc737099e2c344b88c790a5e2ccc62d8b2897431ab459446d78c4a1a8c21480c126da246c93588df20d246c436b846704661434ba984fc9667189434396c10d0e1de42e78c9317425b9c599452f8b5614ba621d8f118f114be2678b0d18f252e429786250d0e310cb60d6c1311514be343852f11da1f3c9cd54b998f22c3426786250d0e5bbc26e8c65165252e428c86ad2a355bbe2d58c34a30b1a8c8c256e7b1f65efab60d86311d95aee4b88b7cad6f485494556ad82f6132cc7d885d116e5b0485055478b9e1a24c439292a9fb622ca7e9768902b10d40bd84cb03c6205442e88b72a8d205610b80c70d72132c21a829d0efe) (ReplayFast.packedGroup 6 0x464c43d419d833a01543348673088a48d40cec731033959e669981db19e959ae02085dd0bb6028408b8032acd3080c093565381c6578606495dd8fda569e40c821a9993332461655a59c1a12b46fd55798bae176cabc558f8bae176c2d5847eaaef12ac6f454cd8bb2176c24c4d7f9bca178c6bf419d833a5332ab9c28f2e21453670c8def0bc636320cfd14d1ae106760ce819f233946c633987312361555e1008406aa67175c2ec84bf2b49548e0f9914091974fe446594e2aa0b1304a3154b985263212a31c291112d4f4e330871d03921e7a9e7c5d70bba32b29e6cd5f057a358a9d3c4c1112e020cb1c5393986662d45c7537181fe0b5c0d98431283e3d9a9adccdd1b9213846e5535599a6357c15f8d5aa6a309341c982e69a6334c467981d51a8d352e14382689a9335246a582bf19a14cae43a891922294b8605c82e89ac3356c6b0837b1ac54a6e2048430a4c335ec6d282bf19b948f613b827b1aed48ee13d80ef0679447e88f83c8a46f175c2ee8043051248dc12645678bb2176c2b3849aa467040c65c4d759aea178c6c951f78b3e17028f7d67d0811478e9e68430a36359f4203518d8e4a1cc42ec85dd079623f4a33514dab1e356a899c1b903524aaa88fccb907994366339866105ca0d0c1a391c2a0d30814ae14ff986fe361a6e3c07b00e61c9439787310e561c740de81ad256136d66c68db5057e33b2697cd8d1b8e0dfc6974e698e4a1cbc398872b0e3a07bc0f492b09cbb17642ed95729ca706b42034cc9964a0cc45724cbd8e4a1cc4188830f079132e60f78224995f175c2ee82d1195b0a2412644199ae210646af4cab9ace33846a780e902ba62f2653cd7f1bea178c6f24c93823a48f2301c7590e76185c9958602950f2a1c2384c8dabee12f42984c85897e225a63cc6670cde1bda63ac0bf30aa4f4a636c0e918c7057410d4c5b858e2f7a61acba7186931660818f66989712f49194c458d0246e2621c2c71821310658b833115ad30fe0188265093128ce1638a32974f063c220836702a2533420181c300ea005c5d34c378eae1cf45169532986b4a6c22091e3050a1db41b3924d02a259d40c78ca12b42533420496a905622e9e06c820a974312ec88f4b9f8e72548a5ced0e521b214047784af78eca14f457b4b978a1e623c8d987cf279e4b1a599c6b531a92cc636087632f4d2c9e80485ff1ff12c3614d868f305e467a57ece531cd20ebc72e4af780a6015c2c14abd8eda0da439a47298322466a300c1a12e5a1ca43998600938327044e28088956f015cb294ab38e8e5cd2553c50f0a524372551c411053610dc43ec6b710f92a3e8ec871125452a1eaf0849094ef074476e4a698ebe4632509c7070f1918163b08604934702fc3c2867109b25d824b8c7852f7616a2490c0bf0f0a14f42d987652f7a6162121c5430a8a199412149178a724d6a46cc5cf195d0fce14e83f2912f17642eb863e90fb248443e870728c521f68c68701124121ee340878c8fbf1a5467d436d851a0932157c36d055e10223e5c4d131e91d3e7b781d51dad181635886048daf1d7ca9746278996165a2aac09b0065133e9b88596899b1e14bbf446f8d921f12234c0bf008601041d14395831e4c4a121c4d909a6090a180c4c921fd04463cd9066817f0dc439b84cf161a02fc237875b0a6e13343be83950d0e4db49d3891b1232244c93588a11156233c8ec83010a9615343b9876f08d204440af8617250e14dc2aa9557091d0e5658684cf0e9e0e5431386251855189e1ca84cd161a11bc05f8627099e1d3c39b83710a6e1d6c3b78903113215644fc8a9d185631b4163439588de13345868395099e02fc38c874f0d7a2f5c29b92870f9622d4a2a8c24899b133436b85ab161a11bc05f85530eb6133c3a787370fbe4d546408c3b0c2e541c6e647df961a11bc05f875b072a133c38c86c126a2268a36bcbcb099b2c3423780bf099e1cdc1b887df0e9e133460380bf161a11bc1638737099e49843a787190dae5464461910d0b5621ea266c737099e2c3423780bf24c21d3c6159765099a21ee3a78c3718b11f2e358966a80bb1fec3e5805d0255189e31380bf08de2c3426783710e6e1f7e31482c68c4f2c3423782c7161a02fc267874f0e6e189c36bcc2524c22f5a313c74f017e1b5c2378b0d0e32546445a8627250e2f5a313c74f0c4e301a36bc627161a02fc3ad846f072a133c3a787370e3221ec36b87df0d8232f243dc67f31222f5a3efcc85250e32e2314c5370eb61a1cc7e891b1232247493588a11156233c3e8830113c61564bbc97750c52627a36bccc924c23212313c3950dae1b04313846f017e14dc586875b099e1d3c39b85ab0a161dbc970890530c62f0a36bc627072a16dc3a7871930b5189e1ca86238b6e1af4c0745518b9e44ca285c6250c2e3082266c5ab180d124e7688f6903aa3f9a1f4c005046d0f5e2d58b808607013491d41798efe5ab205fcb0d08de0b1c3a7830302f20f5c05f8bf9072a2c3423784cf0e6e330c5f68bf317924d0c2d589a2817f124c05f8395161a133c3a783e9099a1f1cc1344cd98ea32d42a88cb887d302fc1ca874f0d7a0fa2249c0bf072a1d3c36083e9aa3e301a05fc395161a11bc26783710e6e1c8438f871d0e361c6434398fd1236246448e926b1122228446787d10602278c1f486c1294e)) (q (ReplayFast.packedGroup 6 0x17cb0d95f31bd10b5e12d8d6706e2564c6be83810386372212dcd4f01ea33840678065248e573c15a8cc71b4e06fe147810706aa1bcc6f740f59a9e043c92a80cf00ca1fe40df8d6702ba04ac1b895931afa44cc07a827504f2369ca998dec837f096c6d381bf2e32043c03287f902560dc41c095931af906fe0b880cf020200fc032882302ae37a469d84bd22a2490c6c9828b1afa06fc6e482bd2751096e067803f021e01943fc828f04b604ac0ab8de91a7612f4921425b8bba175c9b78d7d07025c6207ac0cf1a9e043c03287f91ace057409583712b2635f41c08dc901ea369c46686f327a64dc207acd6702ba353c01c80ef0fb61fc407a8d012d1a0bdc17c8d93075e376207ac03f02521cbc39885dd0bb6014404c8033024e59246f540cf825200e439787310bba176c6f38339019e364c026848705ae369c1378e5d1ace057489d8dd904b60bb417b8d0100a248dc655803f01ea0264019966901a932ae91b8e5d019e364c16b8da704de013419c803919c2331c655523785ae369c0678d9300720134243826f1cba359c0ae8de7067244ec6ec825b05ee340417681fd83fa4c1212dcde704b60ce4981513b84de013417a825b2605397616b8da700ca121c92396ef198e573489d4cc78bae177415a82bf28be35f216bc0651046033c6c98487248e397468082d719c202346638d67015e0ad49e792371af9331e72e8d0105ae33840468065019e364c243804d0672379c923803902ba5aec6be965b04da1f6c40e87f12c7e07646638dd8ac7f032c287821c998f5d7c66342d79cba340414780cf1b26121c02683390072175c2ee936f01fe35f4136963f05ae06cc1a58d4f05da02540df8d6702ba07443ed87f1019158fe2ee85d726de35f403287f91b920e040da81c11a9e359c98cc10f2d81397603284870ff20144a228d7d2632359c0ae8e5d007e02648ce810b03923724a58c3810255397601c80cf1b2601944118487288a35f41368339009a4c646b3815d19c239746e494b1056a06dc65554b19afa09b407c828f06960bb4988544580a20a3c03292470bae17740219593049a4dbc1b882b519c2521cae681571a9e324c69d531980ca208c0678d931afa070467092378386372472ec2c32751121e6f380ed01e233840e08d66819f0ce46f382852386033c07980e71b4e0c3c68043398942121a067c0cf076a34ec0ab828523860ebc6ec9255007219a4339916710124c62067c28523860bb41d78dd9076a34ec2eb85dd246e202c40488450fe60ce46d3830f1a020784c6680cf19c214049b78de51afa397413c8dec86730a148e182ed0bae17642ee827504fa35f46f6824d0c720ad43648338a6335b9c689832503ae07746f58d671a9e03dcb4a4065900a019491bc3b5075e34ec6ec8d1303ae07746b3913b835a353a899c5d90bb6128424394b91bda129c415c4991bc9121e2eb85d90736265a12dc5d70bb21b2436786391bd9095e0f6822480cb364c2438deb0762376441585d70bb2095c032815d1ace37a4b1e81f12b863794013825b1bda13041cd425bac7e17fc680825b01ee52c212bc3b11bb220ac01c85d70bba48dc89d91331bda55dcae08257045235f40219593051609341c993691b92511468080e501c24c62a22c0530bb2176c6498d4f07ce2e1c2ff8de50ae6127a12bd4c104ae3404176820501b544ce91b83b11bb2059c029804d10560a4ca228d7d0452530412b8d0105da0bd410280d51b4e005c04c839919c2128489987d6a88b0a4c2eb85dd0086022464284a11bce1f5c07680f3263333849b78da6a27709bc1398da7227637b291bc16700a6175c2ec8081288a09b413782731afa369c6f692372631511606f8081009a175c2ec87d72aee0e6c6f644879b260134415880500721c94398872b0bb21c7469d83d102ae043468981430aa65d7c6d3826f1bd65db4bb3808101be5d8495987d71a02379417b848728895d9e0e69767044a34040ea8d66aedb05d46f457618e4a1cc439585d90e3a020406f80fb25665d843eb5767839a08946b381cf2d2a353abafc1cd2ebe340407c83112bca353c0e791411acd5d7e0e681d528b6359ab73c28f075e470c1da830f1bb234ec68081e11a25570602682730fad4956026804b1b260ed469d513b8bae176468e8deea23f095489d810307a61c94398911ea2770f4c0b29466a26703b40708de71a02014489d484d909a49540aa816102b6359c69d8053022a44cc0f691eca4ab0f4c12a925528cd4c460269310a4ab5b9c426804104e201340298115233a022cbaf9255262335f4ae08229262149562eb85dd26de338401b92552d755d7e12a87310e4a0f4c1e4884d02c6037cbaf8cb91acd5b9e2eb85d9094237bcb7384a1132e041c3798530909b0f4cb9a884caec3379c2528de4aebf038c0748d0119c2080c188809901be0352abbc4a12aee129cba9c5671bc95cd6398871d195e0e84ae5484d9a46057c1388d7d04520dfc12b8829109a0f62b98c15f07b15cb62509463132d5c660df8dc8addf070467056eb87a6095409c9466adcf0a44377863cad83057409556bba79e0ad40574619831a467230acadb0c2a186492d56ad81c603bc67e52e18ce619849705133808244cab4fc9e127f22552b3ec6170c2a30a2b3cd679039e0744678523580a2015419451938da6) (q (ReplayFast.packedGroup 6 0x5ae46b6463d8526456a290c5d916ea2db20c5c6690bae19842ec863928c61bea066c00f019a1484007957f096e17641d3863d010a020403980c5037a003c02287250e5e1cc4395871d044a062c0f881c125612336214824c8c33055ca19418b83160892290c5d9074e35a42808520819b003c06688cd109a35a20c5c18b0c31033600780cd2af25ae46fd4af1820a077c0ed8cdf199e1bc60b28cb88833175c2ec84188a4355e46b544198de24aea066c00f094a2334566850d01ce175c2ed957f08fe137427d8cd3011a02c43f087eb0fda226c066852105da1b24a4a8418959b175c2ed9630919b23340074ac788221e32466c5d70bb6070423f8731018a06b433981c3080e563c0de96b90bae177426e85af2afe020404280871b8e2b1c12688cd1a2a33346908d1928da0b0c578817b15992b1e26e867323b647b40e681f128da33a2466c5d70bba09346e7871d0e620e943398407119a0e0466a960d28d9233659f8b6108222b1a426c5d72ab920ae89089068c7b37fc2808df28aab014c08e85548c2b51e405745678966159a007c00f1bd1058e074924880cb1c94397806380a6015c2bf400f801e37ac2b28062801f003c69181632d86018e69d800f1a4606c40de8d4f1ace019403141639bd6003c69180410ce219cc30a805302c60454ae98205233a071405546159a7618f430a8d4e8c7b37ac0078d2300821c943988117031a0804926919c8c2b003c69181bd039a018c6b3448780a24ef219bc8032b4d018e0ac800f1a46071c0e28dc919c203a403195cf248e581216ec4bd2b9101960078d23039e07546a780651a0108de08a919c83cf045483440cf8e4a1cbc2e085bb040a15fa04dc6ed0c710196028966a80c70ad416182c11afa4f3c6d3400f801e01946de812904f609dc6d397351af9003e03180651b7a057c0078d3b021a033c67081e70256121c04d41e780ca36f42eb85dd06e20dfc1be8d7d1b920b7412840cf801e34ec08680631bce01946de815f0bae03b404d812b06e20dfc6be839d28cd026e086804b1bce01946de815f007217642ed87f70ffa200c8b384a1094a379424d85530285003e0318de700ca36f40af803900a6033c04d87fd0c2a18f468080490fae208c19b8d7d06fe57440958d4f0216003c11b855519c20b0c0f345558bba176c01f8554866f018c6f38615019e01946de815f0c7a340404d87fd02521cc438e833706e20e84095810f036e353a19bc06502525cd46d380491b7a057c01c85d70bba0e74ac182511b2637b415a83368c7b018c6f3861501361ff4067805300ca36f40af80390bae177431e8da7105635f40218c931a9e043c095837106fa0e74ac182511b92364c6f682b505ba57046709247036520ae04d87fd0c7a369c0318de70c2a033c02980651b7a057c01c837f2ba204ac6a78003001e324c3eb803f1046338415f82368c7b01946de81292e6a35f4ae88d4f03f232f4b47461580ca36f406f80f301ce03b40788da71a0233846b3911f013207b46c9830f01a9026e031848701350cd6141830f2385026e01c80631bce033c0328dbd02be459c0268d93000601946de85d701360e746be837f130d033e25084a52ea637a204dc3712969018e0318d4f021e01946de809b06e2033a04dc06500c6353c0878dbd0136033e06794b48367023c07580ae8137018c6a780651b7a033c0af81290072175c2ec85dd0bb60dfc1be8d7d1b925cd4127958304a20b746d380871bda0ad467080eb2b9a20ac3f2406380c606b46b3406380c6038c04d406380ca36f406785d70bba018c1b8837f06fa35f46e480431f1e09441ce82dd056a364c67081b3015e022c8ce811d2dd634ea0d9ccab0fc9033e2eb85d904d609fc13d8ded1b4e1bc425f863c80c701946de815f119a086c0678dd9039a17642ee86150fca210419a806311fa364c42682ed2d1e34040ea8deb1a76578c6f4406380ca04a4398871d074635f46de815f1b4e06cc03181b519c1018e01c82bf015e521c4a9800b00c61f5a0d9c6730cc20b940d982e2866b019409485d70bba5cd46d38cc704a20e7415a957d1b260cd417682f7263e3402663c065025236f40af80390e62175c2ee871d07420f64a5a8851000600240869167036634ecabb8ce11bda02bc15a836c8c2b019430a8dbc919b01946de881d04b635f46558371119932ae0328dbd02525cd46d3827b02be00e42eb85d90bba176cac1824f1bda021c415d497105523360328dbd0252096c6be97351b4e09ec40e8615909e5cc219cc9050edd096e40e884f01eb057cac840cf83b2026e6f596971a0101966f780650136359c0ae80f5019e00e42ec91431bda369c13e80ef24aa19cc2eb86610bb206d40db8ce105ce331c30a8adc83cf06dc6e441bf811a02ba0d5c2e50861026e0d680f480cb03d403287f90bae17740df8ce1007e026c9b781b31afa37241c081ab1ace0574095810b021a46740298d3a837f033c03292470672079c680808d037e02ba0f3c33904b6033ca998ded01ea01943fc8051288a02846be827903ce359c0ae948702560ad4085810d233a34ec93c957722ee0bb49888d92867303d407480e11ace34040f3c17103ce47b216bc3112bc9096e1b895931afa0e046e481b701e906fe15a81be81eb0b5c12d8d6700ca491c6a780f519c2043c06787f90256) (ReplayFast.packedGroup 6 0x520a2c3c0370092566a2aad4bf28f65742243cb2508ff10e45844239839e0564acb414d80c2053411c81c11a6508e60a681c5029a06d4243814d007e018402f80df001e119c39787310bae1774093823908fe345c67a810d01ce03946b58d5f097a4dbc20c8cdb1ab6067c6ae81c91ac60e04095947b0475121e0a681c100c235b223fc1c1029908e601f85dd0bb6121a0a6c14d01d608e46d78239029a038423f83351a1511fe8c6847f04720534070806101be35b48a0855518ae34422aad141051e1c9433486730de655cc1a980b316ee5f5c3e142378e4a1cbc11b857e847308e423fc14d01da03ac6d580e11a0e0cd40308d6b01be1c94398847f2a460f4223fc14d01da03ac8c68daa8473053407580e101be12f411c847f19fa226c0b987250e5e08940fa858688ff053407080df047211fc25e94cc88ff05cc25e8555231a0a3c11281cd08fe015419a8cdb22b633c40218cef19ee50d41c081c319fd11fe20c847f1a1e340c2ff8cf88aab106425e85550ffd161e2c185868aab003c2eb85d9066a336c68780430aa91ffe25e85310de611fc688455594b2178c67b447f82e6315c1124239897a0534075806101be357c29886f31ae508de258958884070ad4176834a829b33a40308cd3029a332c0fa80df2c2a339a0a6c14d199e080c0308cd301ce33940728cd9199a017c0d681c319a23374578943306e20e04ae58cd48407039c672806119a6154c67381732bf5053603081bd19a5018603080e9029a56f40718ccb08fe0cd466b841919d6226c67185ff0406014406f8ce7097a2dd20a6c0e900c211fcade841919d6038c665833519ae226c67185ff04060144649814c8407003c2eb85d9008608dc52c414d80c203a423f80e319960cd466b95bd083233ac44d8ce30bfe19cc39885d919a2080c66e8407170e0f9c0a68cde846f178c66a420380c203a423f80e319960cd466b95bd083233ac44d8ce30bfe003c2eb85d9195e33542f18c16829b0c44b4c8ce880c311fc078805f01be003c23386730e62175c2ec85dd0e3a00fc9b7814d195607246c1805101320cd46e5919d1b32042c03085e31c0206d46a884070aaa08dc1018239074a349c6ee87ff07020f9c0e9885314f257141028dc1295a382a2aac14d1956014401f80990aaa467211ccdcb007e2d82030c0f10bba11fc2eb936f029a360c65583351b3208a4028803f0132467408581c91b96017c339873110e6100411c8821104a1ff40308d3f16c308dca588d2680c3017c03080df296508e6114806101be175c11d8239056a104c20680c30b5e2eba439c47f029a32ac18895aa829b038c0a68d0b01c605345b08d03001e11fc20c8d0f0bba175c9b78cf70bc600fc06f85d9097a21cc66d8cf90bfe296c5ba4873897a003c071814d16c2340c22b847f0832343c2ee85d726de33dc01f80df00a605a4044828319f217fc68088732c6a5ed2680c22900c256e266dc05516eb48c48c64b6188fe038c0a684b129461bcc688414d836a0532566c00f08ce35fc2ff8d74829b014401f8099233a11fc8ff814d0aa9226e2ec85db28e1080e101831101a9155639787310aa9106625f8418909b115c246482f905e04fa23fc0ef01e21cbc39896ad1a0236ac0288099007e467423f8139036a15560e2812688ff34dcb2485550e621c74392872f12e213dca2c80b30b610336135827d04fe09e423f8da28137175c2ec809a801f003cb5c80cc8fd712948b3421f894e459a066c00f159a175c2ec85dd1a4603341358e0d043e09f41399593049a36bc6cd839301664dbc13494c90a471f1c708447f8ce6175c33085dd1aee4d44ac942d781f20b5a10fce0d04f2361a066cd23001e55e4ad280cd008a175c2ed8dfb1c1a03c45b0821f2b6a56bcabf847f19ce06c4040808709ba354cb28961b1a821fac11b889b038e4b8429186c90d9e0d546d7421f909a37c45b080cd001e55e46fd80f11c1a34e46948039292e087a5b0c00f0bae557469183d316c2336c67380cd001e55e47058dfb01e256940228d3b1be22dd426e957f1ace354cb28961b1a821f943f087db0fda34e410b8d0d2b5e08dc6858d87038e4b841028dcf058629ca6b3c00f2af256945b08ce71a460f4c66d8d3b16ea13740668dfb01e2175c2ee8087036234e43eb9247016e0ad41268d87058606dc6e74b7596ea003a6a7d6630fad34f607c9694843f207410f80cc99b700e401d803719b6333269dcce1076a34f25b0cb61001d348e0078d230bae176c23f84fb19cd348e0668cbd001e55e4ad285d71c1a348c6948dc31a7655746f84d3b84fe03340748037001e013ca4b87e5006e1f5c3fc85d70bba176cabf847f010e1374058918100120ad4095824d1ff12136426800e9a4703340748037197a003c2eb85db08fe557426e81b11aa6023c05887e51a46525c6f84d2384fe370a68ac27d04ea09ec6c595af1b89336e66a95af19b508de02982369a1b0744af44d0181de03a466c4ce1809e01346ca4cc798862f7a65ec1611b8532e613591c324f932ae0788d9096e71bcc3e34b6d84f652d259fc79b0f8d033659f800f2d720334abf8085195514862ec8b6d0a4259f43128b72995703dc11281f51c15033659f80cd001e0704abf8081010a371c11281f11a192cfe59f800e96eb175c2ed847e96c3176c2eb95b4967f)))) (q (q (ReplayFast.packedGroup 6 0x11426984fd0cce1a74bd893ef128d24d64ac86810d52262c198846913322604a6d891b11be1b542868a25007e01144c6899109a613f433393ef2f6224d24c6c98d12b211a44cc8a25130263a44c78ba727de24d24c5c9590d9211a44c0898b12a926064ac8681148e260443e899c930311a452389a112b21aa44c0898d086e16acc69899090fb103c43e49998e6e1d0c3a089991469269e4c688371469262e02d8075007e010c03c86a3054a0d4c172446994a2262c1b389a716ee10cc02e846926d2290a528c9591316291c4d3843b16ee0d9c3a184330d52010c022940d130a24e44aa818f066220dcb78919513c2199cc6349a7936201dc03a807900f6269c49287cf265e27024d3d60712b1262e02d896912b21a044d0898b086e29724c5c98b134e4cbc489912d14a226864ac868100ba102c4ce887d886e21f24c5c9590d02268421b887d2d7a102c02e898a94bb5af44c24a59abaa0a944ce487d853a21f24acc95916ed292e3498a4a92b327bc4ac8a5894a32674528898494b31d0c02d89f512d226743ab9205086e25549dc892510b24fc44c2842900b925661b3895900ba11a420e8a4388160f4c3a1805b13ea25a44aa87570d6e1a3ca13934b123210ec46789392eea2e9c4e4495993ea2614521932f222a25544ac82a52baa102c8874a438eae016c4b4891321f24fd449c8ba71485294621b93f09497010c0229896948f016c4b449598d2e1a644ac4a41817e4a0a513d1eb144b460ca6d49998086011434e85fa8bef1aa4369454f8b5a27421bcc74125b5016e2fb805b06f227d42a78c47122643e459989990c26524c513499980b60de44fa87570a9e246446789638e721dba2fbc05b0a9e244c87c92010a9e244c87c85f712c65f244f4496393ea016c2a7891321f22ccc512454f86f2153c34789f50e721e34205967300ba291a2fbc05b13ea30344f745e58d2617da2a7c955250227bc150805b06f227d439c803f0086011435486810a9e0b94aea832b081621ec48d88df0da6184c31285f713c1153e5bb837913ea1a8c34f89e1231e26c21bcc9fb06f216bc4d8445980ee0104021807b0b1e3c34816837d20450de64fd8b770ffe16b4257845913a227848d188b5114222dc93585390e7a016c3ab877b0b9e11b434498e11b9a17942a788f90c260de44b14995974e29024b1d493132911663ff8a5f1332293cc70823508b2258a523d1150f1a10444c04a4393724b044e44a3d86be11a2510c04b25d9286e01f80451cfe433427090e69423443488c8b328e171c2c8f54a0b8a32546a4d4c6b52a5d269634985fa92b70b0480d494b93921bfc4e849438d0253a249ed20d0cb614ba301c1db1ead162e7c68eaf1ea10fc61f885948b0f1a0496e449b82c23c6a02dca0100ee01d403c807b1382505c02d849b0032005c0e681a70b3e5d3224dc05b282e01dc00c8017003a01ec30181a725fa62cc3b3858b02a6250c24d894b15e2161c49e460393ea1cf4a0b805b121e05dc3628077003a01ecbea84510b165d34c1496c703fe07ec24b8603134a286c5108a270efe14dc3ad85950ba222d49ba88a1115624de2a694350aad180e4f4873d0c064a043de8587126e28f45238b0d12b5161e3588041007e010c0228537091639bc81b8f2b21823de489c8ee102ae344c25582790b0e2022301c6b100ee01e43e387ff095e0f7c1e382550c062904b7c8a5c92bb1d94a2b493793525f5449b405b80b6243a429c48b21ad016e02d89f48637122c898405ba82e016c5bb8a330f7a4a04ba6885312ba0c6c4fd495d93f61cf44ae939b233e25624aeca330e7a246448e88cf0fa2172410a895d06be11a41e997750ee616c43ac85b314852576020803f0862072a18dc76700f201dc03a844d2e9a4a0436280170086011434b885312ba17dca5497df06360f7c39080d7040a0f2a4aec03f008a2dd4a628913123a47643e885c50a1a13f4262859d21fa292c6618a4886371a5c01f80450dda1bbc18d84fc90a7113403a8017003a524c13396c70dde5f54b84405b93de2ddc1638b7700ea00fc00e804500f201ec50588b5123221b402d86410c861ffc87a98b3228e294429c91a30b26284426297b680b72ddc505891910da230c03b807b0b1e016c3128fbb007e39e404780411e6a043c021903f008a431c03b80790b9217140ae961d0fca1fec09595d106e20f7c84a405b80860114a4988530cfa1a142fb895d14c21e6c02d485390a61ffc4f0485380f201ec5338a610eb2547442985191421282e5bb88cf1416283e3ac861d24e5282e39e8a0b141e184c312949314b21ffc5334a0f889a5d34bb4877707a627a403c807b292643d41338643078e1ffc2b98a46941701e403d844d2e9a1cf434094c5122a24743e885c50a32283cbb4877707a6289ca4990f504ce5dbc32183c72fbe15cc34e8a0a941f01e403d86130c4a524c52c8853141d2dde03d807700f201d44e04b758d0e1a3c4ae4b618e725492578c075002e63fc06b4a79811a038430a98cc90a7010c022869d10a50b169fc840d058921ce150835490a719042fb48218eda02fc1af84cc8fff1d34c4d44af885a017222cc42f00b5017605f835f30a9016e15086a12ba9016602a80530e661c9c1e8400780aa014433c866d0651001625784588007016400380050006000402d838100ba) (q (ReplayFast.packedGroup 6 0xa2c1cb9539295d14b6254803d01e205843eb4497806e03843e6446982de587a215c16f306d0e0e07480f11ce90d3e3b685790afe05442e042f189165142177c3c727d60f2a03dc0e92c3501e601c80371c5501d63ad951280bb1aac46f88910a224f0a02dc51911624b22022c5190a222e62021c85f243222e448f85990c961e42020c6a105c20b9c116824e807f0f2c47e83cc806b005c029925c803b1d0c97c9714803300dc07495f4802f005c51e842b14021e0c4fa801700ba00644ce8497003a1d0434385df017e01ec1c58767007e1c343ac875b006a27a44e48433125e176499d86c10ae243ca01fc01700ba102c24b801d0e821a1c3c68919119e0f4c4fa8497003a1d043b94035802e01742058019133a016c4b4829d092e0074b5b83ee803b00644ce8017008a00749c489e0803b005c0218045003a52a44f0401d92aa007424b8411148e125c00b80bf13c227d4349873913de1e34356833108d2246a00ec497002e010c022867d29522dd200cca41002f00d44fd8017136200fc4aa805b12d2261400c86131322007441b89e0803300644f78a47002e261401a86ad13f626c43a28681007e25542098331232500fe02d807500f200641a9803f0086011403d86a305ca19e429884fc80373bcc85f82ff20bd005e4dc8a470036006400b851113dd005e03a801900b601e4177834f00f61374296801701b2261401f80410662179415f82f11c410106348829900ea006402d807905de0d3c35c84c700f613742968985006a01040218dad1e2a405c6d48383070243fc7b688ed12361b543c68a6e80370bbc00c803512c2006c4b242f1808200fc0218e2f1c9639541bf82f905ee2bf2177c01905de0bc42878a5685e3006401a82ef14de1a344c287450ef21ae403a807b09ba14b4369801700b6036403c85f91a0a4b6c48d89132f564bec1a989ab1d8e110c1788ed88bf30bbc00c803514de1a344c287450ef201d403d84dd0a5a031c4a685f905f20bf42fd95bb12261e2a2fdc01900b601d403c83531b5117e600c803514de1a3436989852d7a5f644d545e5803200d4537868d130a1d143bc86b900ea01ec26e852d0da6005c02d80d90086360475d80c7129a4b6c48d89132f564bec17e89ab089240ca177c49700371a0c4c287790e8a1e2c28886830d72131c03a807b0032137429686d3002e016c06c8985003601e448d89131122237c36a86d10c2617942838d05090656ecbf882ef04d23b022f2c5110d06010402182f905e60bdcadd8d971bb634946c083af06fe36fa03bc67909f900764f78019930a10ac500807900ee0f7c02d801b0086011424b874512d227d400c8613003a27843498a4b0bf609a44f487190e421d643ff83c9133a10cc42b93f0803b0064309807900f6177c31f801d133a244437786e50bf200fc0219288803b1d8c4994019803217944ce40198ece1af403b8019126a27a4304801d0886550c1b39665079524d602d801b00f217f413487fe8bcb1d9c2f289e112671a1c02d89690e8a5af4497c05b12d21af421984350f7624e42dc85b7129626e22f2c043008a17923ffc767088649b224bc03513f500763b186bd003a01ec304980d092d17e64aa932b2d3d00d601a805d130a17e401a8077008601e41b8892f0ffe40c41bf83df21111ffe1b885f900ee01e43ff492f86e217e401a8077008201e479287ff87be26344c54643a0d6396c161901e8bf300d436987ff00b601d401f804300f21ef402e835305c201e403d864300b625a44f0898512aa27d44f78625126900d6213899d0b5a01ec3cd86d30ece01d401f8045006a113cc0e87b50a6252ec2fc89ee806b109c3ff89331466016c4b489e1127227444dc8035125e2052499c7ff00b600d44be893314be26b46088a2b129e205452745f98ffe27d44f085f91361251e1b383d0926b016c03a804300f20ad41988235069e4072369c42b140117e626e87ff00ea01e403d86c90c4a190c2998a1a8a9f62b48b99286895f1a5435e86f688b3132c8be9286885727d43ab84af1252237c02d807500f211641a989470ffe291c35b804313de278433f86250da60cc44aa842b2e9e46944c2899d08162562257c459148e4fd49dc89ef127210dc4ce8ba713b62722234c8df00860114bef85f90cfa5b9222cc46913f624d42a78077008200fc021807908b2102c15e82c100ba38b44c283df06fa391a22cc7ff13c2153c523807700f227d43ab84af130a0f7c11a8959133a109c22c49358a9e24d420589470ffe01744c082b500b601dc020804300f249e44f083df046a404c1be8f08931b0104021837b06fa3c424c5c041008640a41c08f1e930324d4205805d130924d6234893513f525661ac8472926b24d42a787ff056a016c0219279130a278411a90150f36407a49ac4af128d153e234893513f61a542a78a5912a9153e5238437126a11a44fd805d0ffe01dc03a807900f626144f089f506b2173c39d8757277224944e096ff0a9d24d6234893513f5251e23489fa926b10bc4aa442b80b601d403c842b06a65d3a234ca47130229044c0846913322564354898b066246543098935106e26344c78991134e29244a398e91329264602180452f15263e2348959133228949f7498d9316256449a88370d021aa4198846913322604a6d891b11be1b542868a25007e) (ReplayFast.packedGroup 6 0x3bcc47288b712364a8c382919e9de71c44381952a874f18e425a83a72aa1253e4a791f2942714ec98698c287df104414d868f14260fba4acc4c912b13b8634188df110e139cc3f86d09d8f02fc2ec876b29113b060b881050bf52a8e3478aa29d771df428c84c90daa23b48d9985721fd005e02880169d5f5d343e24e7f845a092a73cc5b10a8e5c3c0e2845d09f939be280964b0fea123a734c0392b6d39962f796852bdd397602b84b50c79396608e96e89c9f047ca964e4b8e7a5eba301c1d10c0539262cf820a9c8f122c47b88a922612bd62878af495e714645794e2f81f202225d5c05300aa0f1a5cac8bf0b912e4e0bd97f527c1256e732895b057a0b0c72c495b92b6393a579c51115e52e4616185e315b501160228b95175501160228b930a2a2e42716cf9f1f6e1b3c7e14e2b857e398a6ffcee9144a39d26fbc6670cbe48d26f9c03d007600dc7244def9e8a07547524ded810e52926f5c319254219ea6f4c36d073d379e32587050b253796ad5820a86c70d8c1264917922e22d24d1c4d71345377639e87729bb33c8c1bf902e9b931ab48df48899112139a6e3c5610b09096636182ab087e099ca0f970b01420ca2009c01304b137060429390992b1a0c28c988896e318c42f94b6796ce2dc43a58c949b7f0af41bd8ac29b7b044c0ac83e723ea086a6d6c08f030136ae147828b05c136a634a86bd0f7a1bd26d3c10d1335366e07095cc9b3303b4b0d4d9783be29e24b4c40f12d13656312867f163234cc5884d9381e21dcc3b7894f26e534ce35585151a650ede329864f076d364608981db0305360e9a68c7c9b03612c63e4d7f98fa1e9c3d488b9281d2cde13f8b36905f0d7c1cf400b84de52843f880c90012002c4174d7d8aca07c4b614d7583ee47b26b4c0e1249628926b3c43727713576144839e991315842dd4c7d98fa24aca0d88c718cd31f6495941b123a35744638c8912561e9c3aa88c71ace506c6b485af267a30e49908c7c9ad3506c8e68c7e9acf24acb0388c717a53576c698645298915e62168b52800b0014aed97ed0af12ad66218ab49aa315343b98d4f82520f4c1d04d3f85025e6a30ad60f011a185231ac09d0185097e12f8635308534de25f85328d3f1074b6a82a506c24f6434f82492e6d34ce2e297e90da1349e19897249a4b1df4c5c4477820e55a423b85309a47134423243898e8a0e2268bd045207217fc8084d118d5e4662680c7431a024d1ca6d4d0f8f1e1c1c88b4d07a23646849604d058bde3f2a1c4c03b0072103c1c44d018a725e4267fd39b24064e7a67ec1dd02b6295cb09914e98972de42078b42911f044c0ee818080bf076c08987ed10064eac02f813e8d631d8424586b1099614ec4478504802f005c625419d802e067267cc0171cd133de00b91b09243005c49049a3802e268a678c0172d512ade00b8ab69743005c5d04cef802e4d8a672c017243d338e00b951499bf005cb9744bb802e12ea63bc01718ed336e00b92ae99af005cb3f4cd1802e5c72667c0172e510d9600b8364999b005caa44ccb802e5aca655c0172a9d326600b96869927005c9184c75802e5592623c0171931302e00b94ce975f005c8d74ba7802e50625ccc01725591eb600b87ac8347005c0d14b77802e4ac25bac01725552c3600b91a695fb005c8bd4af7802e46b2578c01723392b1e00b90f6957b005c8a84033802e00ca044c01701112a9e00b8699299d29be73382bf206102a605484da94cf1e0cc2e499d85da0734968899c8cab193432a99010f1521eec80887a94c31b14360826894bf4adc3cf4a5d802e12f490d4a59a58607840ec8f5a94af056c09f4a5189ba2a9a314c73d0c5127263a389c88fd7013c3f549178efa245a497c171125d08e60898238949f0d8463a41e3886a078a181c03b0605292e3a3931c94931d0c969447f887611fa162c29b0589291e3478ac6948703dca914a418bba2af251ec73d27051a262da90f08ab71ac42ad44eb8d1213aa4c5c157131528d6087899a909b128c42640038586000a519c26d2ca925762d9895c895f1ef42574a2b81c65a323e5c5db0f9518062248600944b0384c664a1b86d65f2a500c0bf2fe527ee05f938e93eb02fc9bd49ef817e53424f4c0bf29cd0e7e05f839e874b02fc1d243a1817e0e823a9c0bf0ea527862d98af680cf02fc033471b8e361c7438f8719071d274605f932493931ef4a7c485b886a216a4e0c69b181526e601497ce93631d64a8e49ad8d265f0a468c73f11a126ae39e9676934f1de4bd549a18ef6606a4cec43b2e0124263a2890893331994c2f49958efa45b24c8c69327c91d463a89744931f02fca81498d802e13041488df69317043409547eb81e21faa4c2c4e100f526064c08a9c92fb25f4805498194fe1044539497da17a076477849698f9e21641ac94c70c9a0fba4b2c3d107920484b744961802e19cc8f74421884259ca4acc17b27e6483243fc06f00ae014c03987190e3e21fa4aac7190e3e15fa4a7c1610ee525363ab95112e91252e037806d044924e68d194ef24a124d6436918313b50eee1dd8734845308a42aa4933840e054a1d1c0bf074524bead0822490af02fc8b4483781ee4502369c1672b3a52120d9c2c1036517ee00b96188bf300dc6a745e5839e0502246c15f04b64592006c7f310e2032c006848c8ae3))) (q (ReplayFast.packedGroup 6 0x86a7f1ceb928da39127e4c37f2085232687290ef2101179e46485e69ad30124adf4c5382ba35a2627cc4f18a508a67c98fe31e0a3f241148fd28643197c333832086830d0407880ef20f10d067ee80f31ffd0cfe1a0833f011149560cd85be830f061c1294c5598aa402a928c0fb263d31567e081cf1f0d314e62a8c52a013039c0798eca9ddf3bbc804503f9bd645aa7c2cf8520110fc629c83f09c3b40fc70e524b86fa2d12918c37d246149260ae81591df93d8e7b18fdc8e9f1d3c7f552439eca075c838523781c603a4713438b871610c2863d0c7200548d622e8546a46350d47b2521f9032206c3f69247289201ec713521b89a616f2903c71d0e621cbc5bb4d31acf234c281fc0ef207d1b3e7c48f650d9e3dfa902c2d32f29480e2088b86a3eb203c0c151ef8b5a16f242dc53b10b5470e8068e2d039e41a487886cf1f1146c61a691c9086146be8d28f951eb607747f851a5a34a3eb40eb8f46a34b074c99c4eb183a23b7a748c27b23e53a267588e8903a2073c74850d5a1aa469475381d51e8d46b648788f0a34f0a349a4511b9d4e38ec88d8f46a34b07440e78e98a1e343c47cf504fa09e2ec428a8bb8a01b40347ef51a18b565d0281cc8a926813bbe81c8eee80ef199c03b44f9ad7213e28cec59f0b610d8e0e28fcc81571354055418787420d8c0c34af18e621cbc578519599320e828c9c75b0eb22fca8c7c00f22fb3674acc5061861a0d4a813c1732c2140760f891ec9d27012c7494f9d89725c82530c22b14c13d8e7b181cf1f390b2e16c82caa0274074813901304f241828bdc6610ce60ba216dc2cd05b619ea8bbc6610ce60b9a8b9c9e92b413bde33292069d37197c9fd43398e7e23dc19c4c4f8c4a187462747779dee3a6a24ec4b309391dd63ba87010eed45b66ca8b1aa17f42fc5704399abf20e640d3515b88262b3a8a8c443285d451e4de851513b90b7e16f9656a2872c441988ad09e573cac608458d82d232840a8858ca27705748f9506da51e2f5a179c2b905e629e27a6cb45018e2c1a79dcbc30a32304a75fc04f009a012475f4f0185160f7a77ac0291e75395634d96f49c83557c034906c87570eac39a86731ca9387e70f8e409d27013c7494e9b9e9a3bd40ad8f00998b3a6c6628c1a960b1894582501da04e407289cc311231a59ea70fc0ef1c3d390670f80f301d639027dfc02b2e853e167df81cf1f0935de0cf935515b5336600782e119b236946d88b911aed43368668fdca26731048998331159e016c56a5133962a016c5874f4189664b3272ac3252385162e72a858a9e7700b40d34ea1812a032a578c12715e13a6e312959e9d17012c7454e899d4207547a0458b8b163a2474d81e11e75448619b958c9def057477b4e0f82b2383c10d50cda19a3d8a88fc0bd0111409e13e827504f63e2c813511b811a07548b295e110360cc4abd501d9f16407288cc0a7006541b62ee87349f1709acab08f8aa03b09dc13f901c9f37065c0194497892e1fb4a394e8b809a01247454f619f363d840ee906ca22f3b2c7cf81db1ec943de7ef8ecb03aa3d92878cfdf039e3d927ecceb31525296652c8edf1fe207547ba412f807204ba7abcf4303ae3ea21adc35b18213d360af815d02ae3d327a8cf571ea13a1e743904a837f39d40df8ee89d570d7c1d24e2f80a238ba747c05501113a1e25695c09ad335a428a851928d939567448e8f03b2075c7434e3f9c7e439c25390d09c7f12b425290da9c433b2ca368e5a9c3f387c07480f11ca9387e71f80ed1fb1387670f8eab01c238fa537ca6f1c3a3882759c5190a2a2a8270ec0ed01ce3872710ce4101c23aca537c0e901e2038c710432794de0c9a86acf951d72076c7ad4d0d9e8e3dfc74c8d0d1ef543360ea8ec8a18f3ba40ea8f7e9def05840ac8ef686b718741ad4e1f81d2038c70f50c18d021ce48c950bf86622c8284ac96b0662255a834cfb72006073c7bf502f82ba40ba82fc35f0745413e28c8511179941363208b310111412625290d4a08f0b0405b504583fe636a81bc055206d3a4e0248e92a07f03940758e1c828704340a14fbb85f23eea81cc1d51f0940de64c803304560e9277dc1d51df540ce0ea8e34a05f055c7aa40cbabba032a77cc1591df140a62f19023857e2b6a10fc04f043d406e56c8331163100069238001015d405e0b095c5109e074caf5452d8ff214b267ec11319f9095e0b280f704ad40560b4858ca02305ccb0f4ff9895258ea7f2c7b10f813f36330867109f91fd628095e90fea21327e1c31123953eee1608a788be345a405f83ba890317c42404f8d85a65cea7c5cf8b1f1a09f4137904c9f1b3e2c823827320c13e2e138827f04f641227b6d04f04de418a7abc27304fe3f327a8cfd504e23f927a2c37d08293cfe13f97b29e6b12c43044cdb86ce336a61bc539186d3cb629c8d829e5730a428c851518713c8e3b4857e9d5b4f24c6a4e9fa1ea5b1c9a280312de93a5e7568f8b03b63d3a747cf3f1f1a075474f4e899d1e077c0e981dd1d113a3e2c581d1039e3a3a1ddc55f0775180e78a8603039e3a5a78dc31926d53c567c986031d6d002e17c800a9e233b2c280907494df3a142808f2c8c87190c95e8a6e864f3c7c7428eff1dfa056c1934f0d8b7257fa458c8b13185372614e8dc89e130edc4ec4ef38d1e0a643bc84cb0d72) (q (ReplayFast.packedGroup 6 0x19ea6a1cf7b1f1217fc7af411d9dea3efc08e91189a7b130425e86f89a1b12f4b414c53898212f437e4c4d801e12ac2518df48f6b1c9433486610f6a0c4437b4c3d886a24224a4c76d307925065f28c1908da2efa49fc945127e25044a48a4b12a10e1e29c8386956b1af48eb4ab1868e0d240444aa583222482533d4e315ad278621c8b8c932f1e446f3878e928748045de47e18ef61d7499392008f2f13bc37d46cf8a724a5494345a7978e15a68da91b70f1d12369008c00890f28b445f438b887236021adc177283d0c9e2e487d118f90c565e99529221d06363438ada82832a942878ab080f305040c680b300f21b241dd430f801e119c4cb8d711c0233ac6ab96511a8506360a08ab50ce219840078467190606340db830db0b216c20c6c5d70bb21b243e18e05031a212a185d29d06150b6673a90031e624244246903a82831b2403c8141085e0eea0c6c35b0a32313a0a0c6c905b214f40a087970f86299c2d989e10332323426b84ba82830b643c2814100f206340df8ab5061a0c3c2b285b31bde34f40cd85a714b2114c1898821059610c2187cab50282413c872430d8b2201e40df85531fb2400c18685651efe05640db81c91f6e43bc73a430d9fb2439216cc1410b6106fe0b991ec8283050436487c6828307240e381b700f2070c26e8ab50d92154c16c82ed061a1e0c3b292e523921b142ae85650ac21ed41888a6f21aa06fc3678d59056a050492491b10fee0dc405f8dff0e6a0e2c193430d836e0b642d5807903860634364840b0b820c347e180f9062a4a74243894329360eea186c5ab031a17040e381c905b20bb40e18ab50ad225f403c81c3036e071c0e482d90b5606342e08ab505da15a488d80531c2e0c4c184830d061e1c843f082d1293608c450d8af68fc302fc21f84308ad3170480590e51de239f46298f38877718ecafb92090b1d0c3e2b485c11c2e0eea16cc0790d9238720dfd0d514de356492481411c3e1f8410e81bf1fc506361878ab51a1a0b640c6482b9056313428a8c3c85b301e40e181b70b6216d40a89124831b01e407c86c9069a036416c802b031a0294bab919b1191343618781c3036e16c42da8d0c861f01e46b786c91c3a0c3c7148ec50aca5c1c364858f010e5bec21497d1078d3b166b78e29036e070cbbe4e6f8e4202fc8f14e2980f21b241888e1da84252542c74d6f8d921f1c55a80790386072453781b72026071c26e81cd0d92154c6b785650ac235640a0924910321fdc3f0821d1fc606fc15a834d05da111436784310a2a0dc46ff8e3128da3a126ffc6192f263d1a0dfc1bf016e129428a8e311c6e00347134d6f838606dc686c1510419323629e984e98cb074c85e4b3f86120c4c33d4ab58d9201e425e9566941b1c841e448c9990616c203cc1c300f120ae28c8c4c85eb414c17a82f91d891b3e7988dff10563dfa33ac4a51cdd13e627c81dd03be3a6227ccea703c23d1a03cc1b700f10b1e331867509f901e690f81c9058e1b3c26095c92c7205540b48b3f119201e46f784f88d3b283460844f98aa62ad46b785191c3901e636484c12c7205a40ba815529b257dcae484dd0d3a4a7403c84fd18ca13e48d24c658aa63872464c1550aa6435455a90d51ade146428a88c889f313c46468f1b01b60c7427c42c783920b1a0a0d2490fda200c6868141120e044c77f42c78d921b3c260963902ea0544ae48f151b82073436485531c5235bc28c85111e560b1c6324fffa336136406c4f158d9e58e40ba84c102a2572478a4ff788ae128c2484fe39f5e586c7384f1589ba38a63bb81cd0aa638a47ef8e4501d63562714ce291eca396c7cf8e2d81d24542714c0ef1c5a38a410d4e2d81de3bf47a38e372386586a714c8191006241c0a08e2d022638a270fc8191036200c9238e1f2cb638b474c4e1f9c62241c71b4e1d9c3e35bc6ac821b1032206c40192471c3a3bf4710ce2d1c6138764838f471b3238da6f7d04f20d135be70f8f7f200645447db46038c0637bc78a4d599e0e39147ca8d6f1eb534168ac842907390fc60bd83f080f31ddc03c90031fbe3c1c7f38e451f2a3d6c6cc827b00961f947fc87fb1fee57446824c8d9ab2073c6a246cf8d9e2cfe3648c8c919338747108fff1fc51b3e3648b3f1192072490f81b70386387c367521f8d922cfa006c907001a20228e1d247201b206c6364fe9843638b640c881b1006491ca3f81408d9f40342a98fe91c5a1b3c8a8c1592243044c8904d6f920e4904b0d45e5822617924a1c9431add446ec6b900aa1df023ca374fe9a38623262b288c899f312ec1e5487b8d5221ea4b2c73312c907ce0f98cf89dab3b547f4501d82ca4072830c28320c1126e0ae849a8c0705dc30150798efa5f32693c6851a4d17960ac85e49df31a04c4541f983f263720a1c157028539963b391509bc3057477c4d55851a3992136c26d293d134626896de92c31cc44b04a6182ca48ca490c9e112411eb61408a608c0316dc30043fd87fa1eb262fc0e32c7d2c2e39e8c5e8ed31da4585425d8d7e0972671c73b289d17e607485f899af1da46714ccb8d46335a63dc6791995313663d85111899250e6f081d31aa9121e5468a8b153a2a4429c894288ff121c23f8435171d404e105856504213f2679c8fc921313e2e7c590128f2f1e5c3e34d91812a36427ffd11b243e) (ReplayFast.packedGroup 6 0x1cac02a8335076a481a69ccd391ad94ea6392872b076256c490353918f3623226f4c7310bae1774059879b1bd1368e91e8da29a6b01340258d34a2a30b7c8a8538f85a6542a6f7cdef171d4dee34a950c91f72c9458a8b1711f62c729b9c9e513ee185c4f5514da2be20bc1e3876b307d36d68a68db515b53fb633486611fd94dc62858e18a6c719a433093630ded225e0398071112d0a1e14383cca6c752e437d5355840e5b0a6f7cb811bde2e2a9a8c76d1cae15b48af534d8d7a4d32888c1692bf64442761c04d00923b0a7bcc04f00963de23cbc6970f2e19ea807c27f04e209dc80750159f1249fa7f6c56520290f0622983c12ec53db67f68f6ca46748cc0ec81d31d4d405669e9014a51f4a3c1e54f3d896258da74ecf3d03aa3a729a6c6fd29561bea6f8c4a31be14d2ea6f83bca6931bec37e86bb0c7d41262569048a68f16f4b4085c0a6831af42e053398eda0f32995c75729e21dca072c71f069d002e072800aa46f44f40204f29807200f47944cf98eda33e2200d5570801212e4258d2f0a413ae691b8eb91c894c46988907a85eb0bd4838904b05fe3b2a993c08d2bd94c96043807f0a554c76afb90eaa62341d476590730fea3e7a93fc66724fd4086a87919b1c524c04bae427984fe09e481044f389e6116a986c7330afd4c0e3b682eea5fb560c16f50bfa17e30a297dc10d1441126e24d92faa30f1db48c352fb9fc2057c0b08f02a5f311d4a5d420f82a24be4107518782a250ac8c352f982a2112cc194f219e42421277bc0b31ded4bb6146824aa5cb226c1c6502d85462e627e6cfcd209e303a790cf2106fe40b277bc2a50d423a6c77b867a8f7316dc3e387b8a5c3034c0555295a52a4a1a96ec07100de0f7c5d5431b8ec20c6a5caca2d17292d86bb48b61120a192cc4e4917922e4a1a5c3c61309065fc45c34ead89963ab2969c909162d289e3ab8739144d4b3632b864f1dc14b0e9ba8926a57b310460145e78cfe179a606cbbf181a2f0295dc53b0a722f6a95bc33116254ac61e883cb19422af2957c73929b54ab634791c6999b1a345674baf83422ebc666516da2da2c7a955c331162945b68b68b20a52b22e44958b328fc317443f047a5853a10dc3d2513782425c3a5d1c7430e722e8a672c77f06b21d2c89b433986b20ce232cc7430e8a2d1a2ccc45f0151111632c8598833b067422298f5000e3392947d71b07a14a2631293f8a507136426b800700650176341805c8cb31dfc32c52818d761dac3199691096259b2916d28b245a1e328b8c2ef04d245c41af83d0a4f30aacb685111ac4e1bd2867c4ef1ab1381670286faa10f1afc1a196eca037406c6074d679ace44448674dd99bb2421a24bc049092d4196332866d0de939867309064a45750fc34a922a9bc337848178f02a13b00e49c58a349fdb09c413d904a9d7348dc0708eb88dd708b403342cb85961bac59f834a9f9b413c5e9850f177d0e3600784671f99061e0c3838d04a5142e6628c190a1630a27ecc28b0495351e39893cf074933d66a381df19e93dc65fc8b7f081e2d227abcfd917d13ace5398a9d082629ea0a0ceb302813d567ab8f911fda07747aa4ea393f63efc8ca4e959d463a547b881db1db53a560ee81df1d2940ae6d582e1072e0f7a811c7811dee3a6c05989f122d53b7623f8edc9cc3427481590231cc106260878a3507ce1fdc4068188995b08b465651c9a39249e47f64c6598ca402a25bc4b72e4149e68e48f9103be3ad27d4c08f012a389a7a1d2791f713a8e7518fa903c23d0a3f1c2c10fc606ca93cd07d1cee3ccc856927921252db60878b6ca4f328d4a1181b29f57199433686f89ee704148a040ab855a02aa191d55506453b7676e8fab03b63dca936c35f07413a9677581d11f712db61be8b6c94ef3a940e98a769d4b3eac0ec8ea4a4bb3a6cb485241821e599cbc94f8d9f1a0b4c014969ca4673e5475c81df1fe13a860e88ea09d1b07440e78e8c8c6b03fc16d8634a43f02540478e22a41303c40779076a3c703a40788e729eaf4ebc7ab51c9a3923ea40e88edaa3af03c40718ee4a393074c0ec8ea2a0cf29ec54e840f14fd3bee85e81d71f0d3a0e77d8e82a06740cc7124b019dba3dcc0ea8fee95e70d941d049d18c4a2742574cae915e62c02726d0c521d2178c81e4e2b9c9a40b47159066a3870df488251b781e208e28dac1590435433e21b92249cff1d0c8da44d389a614a223bc4770a510c8e73f8322a033129c8674093812602444724e57817e5222726ce4d1cae0b0c80c4e4d85820af472640cb81c6032a8dac7572f8d46c625b84b108c90636347818ca2a319ec04e82b2a2331ce49ff47718eae54fc3b850ef8e761dc2542cad315b611b45674a8396964b245a14a8195062a142368a80a0a71f3c9974fd995a610445be43ef90b21f3c1f74e8988da3a227c4c5270a4a0222798c08528ed3c5636f8f149e370a8c0194ea181c63a8278ac6e7020218d2784d1b52a613b166098b83081e2d326acc6df1ab131de2228c769c53199433686fa9c3f003c2338d8d1b3e34bc8a6823a9c0b1aec7024e1d86fe0afc5624e0598a663da0c5c6690cc2062c37a4dff887237fa700c44b078d37fea719111283537d629c8f089bdf30dc5be494786ce251c1e54de78d7a5bb26b7c17523f1251e0ba95a119422af44a34d598dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c0459683248e13740588ce68a4719cc33082e7001e00f423385d719b235e42ad93eb15b6496c0278ca68367019403c81c519ee06c40798d5f0ce6198417385d72b5e336468a855b27d636d43e386c9067a20fc9238d530366339a1f4c6690cc21be429140f38ce619840e282e70e62175c2ee836d01e652e41cf818ba4b2373a079c00f08ce0d8c3398661038a0b9c2ee85d706da38ac54240c98ce61984171800f08ce175c6ad4079838e019606480b300ca003c39885d70bba01e42d793a3049a0e94be8917c80f30324032800f0e4a19a439787310e56175c330871d0f3607240db85af0b0a63b403c8b771282343469e818a8193019407980c907d23fb42fc882522ee02e457848258e62175c2ee8d2104a117e603283e90cc219a406486f91a7a03cc67b86730e62175c1d282e32c6e4fc21f4c7c701920c9633485d70cc2176437b883281e7019406480f30192019419283e9039206dc6a443e980ca19a433081750f8e34f42c74325839236d4079d3a3119903269d38065801e19cc39885d70cc217744128e1119ee01940d681c105ce353406485af27e61cc41d5892f247a0e92064c6730cc20b9c39885d70bba03241d0825127e21774339866105ce175c39883a104a2026c6d240c98cd219843e38d891ee61be2032c825001e1cc42eb85dd00ca02cc2d793f300ca20941d580c90e6202cc91e83a50b5e5684650852a819320943988065016638441d5923d074a16bc69c80f30cc219a437c8dfb247a003c01e86730bb21774ad08dbb2b0a06d4a2c80c3064a022cb8d8cb92b5a1f343f68ddf1a1617e406495ed05f2363a1d5c0b31b1101964128cf70ce61cc42eb86610bba01941d083ab036a0b9c1288d9d24c10eae330866907d2209470880650f8e1be40e584f70e620e8400785d72b8e5662032c3e9104a19cc33083ab036a4f0c173923d00c90eae1f488251c22072c69c87250cd21cbc398872b0cc21c743e087c70d921be444d84f7020237c469d85b10b6e14aca34808719420eac1d295a9247a0ad46b6800f007a018492d8dae87d334e470888250e62026c9e18cf30742560c6ce8d6d07d2373c6c382bd1b5d33ce708882519ee026c7f295951b460dc40da8dc2990b33dc2ec85d70c724d8c33486610df632141468d9d0e620e8438e879f001e498427b9598904b38446e58e2f113607240e181b70f361c9433987310bae3f943e38409104a16c426e85250a4e06ac6a48d05079117e667a81d303b233ca0d5cd5f1a72003c23386730bae19841c981ab05ca35dc2fc826b07ba0222412cfe50b5620946a493251199352633987310cc20b9470e48258ce61cc42048d5f001e119c2eb8661072606ac1728d7706e22a146a48d29104a377a717c79b0cd2198437c87c69b9738443cd86730e62198404d93910b3e07240e193bd05ca372c70ec3a31bab19cc3988fe52535372eaca8fe506e2370e6ef8dc31ad9212e39883a3109520ce2858832866b003c23387250e6217742ed95af02da0a3c8fc917b026600cc5ba833501f22d6c71783d11ece130c069966519d2373a6ddc6610cd21be433982e70bae176466c8c4f150a142c1608cea9b4719cc33082e70e62175c2ee8da3074209446d2d2590835368e339866105ce19a46c486f9247a368c6274d898e62175c2ee836d074a56526bdc28f0e4a1cbc398872b0e3a0ec45ad8b769ac71bd44254d21a47a0e8231dc085031618ea628cf67069a02040c54c4f871a003c23385d70bb24d6c2b38dd3189e314266ecce91ba1106e39883a108360e3400784671b4a34846bd8cdd26b638746dd4ce9801e175c7098ce9172236226a6c7250e5607d40f892068acf003c6bd85e31ba514b68b4918c84f3003c23386710cc213f4b9a8731074619cc67b88e91baa06d492c85671a9a358c6908dbb1af6374c6e582791a8214b26eac0bb15e306d4578412f84ee04ba6c6ccf724b133b68bd800f0bae375470c8ced17223632542c00f0bae2a129f9c3a104a245f29f8ccd924b2156a9f5c2bd058233529f2c5dd0bb616c463a81caa79b1fb4af448cd801e119c392872f0e56175c2ee871d119a390268fc15d02c2347a296c52d2ba136d6339866105ca003c23385d71b694986339866105c6368c9308ac29a83340c19a8ce0803337ec6a9801922d235026e1c0611a52354c412c10f03a622f21f4cdfb001e00f40308d291aa6361c087812b0ffa1fe441283e904ee370a1f4c3e90fad356e6ad819f279a2b6a814cb8315b210446094eb3851e1bccb884acd9c1a2e446c34393801e119c392872f0e56175c38e828b072639022adc00f0bae33746bd90291ba501960da85d70ce6198417385d91b9e226c6d18cf700ca27944f580551599019639883a50bb2368c0cd818f19ee27547598065139a26f42ad89eaa7b30d3c2dd53d380c234ec6f893c9a302339a2fcc00f007a34ec6f887d7248e339c05b85f91a91357e0308d5f01d6334a11bc7250e5608dc90382090b854f0e8ce81b507194e4600784670ce219849c8523d801e119c33085dd05164f12079c0611ad603cc6af41ab8ce61984ac981aa9be337c400743039b1a0c0c6cf4da38e620e94339866105c649621d5c3af075535e66d1923d04ea35e265eccbd1ad9340e02780491a054ef62eb85dd2b0610a41b64dfb801e12a46fd53af8e4a) (ReplayFast.packedGroup 6 0x34d42d892b309ba31348c093d319a5033621495948193000400c87250e5e1cc4330871d039206d44b880c9019a06cc37984f70f3e16c20d9c0010bae17749b781c90366367439883a5001e08dc2d79598846f006400081c9000606d40d987310e3a1cbc39289710b6209e470541b3803200040e485d70bba4dbc39883a5019f47e40ba8e0a819b175c2ee936f00061cc41d280cd1b3a148470940cd8bae17749b78731074a47ea064c7310e3a1cbc00c8725036a25c400085d70bba4dbc0e48673016623a42d84003aa0a382a000c00f007a19cc2eb8661037e033c11b82e71abe20940648cd90ab64fac56d8003095603340d985e30d92335468c833d02ba20fc000958a80074fac0078d8b1a5a33ac5b2827500060574734846b290108de06781bf00321c9439786730e621c7411b8825016606d48ed826b92e216c211bc1bf046e1cc406783a10cd219846ce81b504d61be427b800f0bae5662135cd9d0ce6198417187310742003c2338d650a4236c46e98d8b04ee0af44a94237819e06fc00c87250e5e19cc398871d036a25c411b8335104908de0678731074a0064be88e0a819f033c0df88cd003206ae9d18e0a819f01e43cd87c1046e06ac00c86690e620e8c06742378356072433880190e5e613c33081bf00f21e6c00784670e4a19cc39585d70e3a0ad421482e51c820e747c58d5f0b624e8c26e8cbd25ca313467093c88357006403c879b0e4a1f043db83b10e4a006439786610cd206fc03c879b0f8e1be40db81c90e56481c44d858301f619cc1c982e50f8208dc20f8671309e16c42c284dd0a4a06aa11bc669019d06fe03c8019001e19cc39885d70cc2177404d81bf19ee09ac173838d06da0e9419287310bba175c339866105ce0db41d2823684d706fc00c87250e5e19cc39885d70bba1c740da897104d60db419ac0b323b616c2135c1bf0bae003c39883a504d616bc192c3ab22f909ae0df8731074a19cc33082e3003233dc11bd2591ba106fe03c809b003219c4397984f2721033eaa1843080f3385400cc01900f204bc06782dd1c2104be3798b73016616bc90540cf819e0064b9a8661109619a48c68e110aca4442067c01900f2033c09786610e3a09aa097c019025e01e2067c0790032071c0e481b7025e1e6c21680ce825f01945b98e10819f4ebc032828f08321c94398872b2f8a0f4490393a9046e1ed410492d080f301e40e181c1037a00640d68d4d28b65cd48bd838d19ee040c392872b0bb2176c80e82252cba637c0df9207010a18ec3778b5b033e126446a85ad019d01e600c812f01664f3c398832500f20e7c2968019025e02cc9e78731064a01e41cf830d8bae16bc8c74079825e16b405980190e4a17742ed828f00f207140d8816d23f204cc0198b7501f22d6cb7d834b11aa034c2e04079864a198438e812f0f3e006405993cf051e17642eb8d1d0b5a16bc67b800f1a8e56846b797c523f60d2c3de8079001e175c0da94591b9e34c4186820b1502354c1f38dde861b112c2e042779ba635c46e28d8b1a5a355c0308d1f04ee4272097c30d064a33dc00c800f08ce5cb41f483bb0f8e1f0409781c503620d8c0cf95cb279e27bca6483490b622dd42db80da833f003c23387310bae0e7c8bd92590ace4d6c5dd412f801e119c39885d70bb25cd41d08d9d130e2d545ab8b51169e330c0cf86173182018468f8dc5025e34b2186c019064a33dc1f4800f08ce19c41dd87c1079207140d88363066a0c342c243c98bae17741e4936f2786072a1e4c3e907763f943e387250ce61cc42ec85dd074a35bcbe283d11fea062a1ddc6690bae19842ec86f526e10c9600c86690cc20c94059879b0c763844b1c86f507750c9600c8325038e32bc0e481b707d21cc41d187250bf237543e38fe521b20f222fcc731074619a43308d62864b06dc0e48019195e071c3928731275e0c941b884291af60fa493e85230f8217e4c7683d08bf3003c23386710cc206dc0e481c7007a17642ed8d39119216442d9849f19ce377c6948d411aa63fe4047924103a635aa291c28f0cd219cc33086f52dfa31421f4c5d70bb2541468e8e10864b4ebc14787250cd21cc439586612b2a5f1490383d11fca1bd4ad8426b81663acc3cf40799b9e2b346734065820e12f4649401980ca01e405981c5038e06c42d785ad037a006413582dd113637c41928cbd07d214a425780ce87d3357c007803d08ce175c2ee871d16ea340c099811504a23e2c69891f301910c9605985d72b5e33642ad93eb150909ae059826a861f198433486f90e62175c66c8c4f073e35e49f5916903660c3a135c5d70bba09ac6dd93a304990426ad78dba803301940e380790cc21c743cf81bd038a16b42d781b10166003c2eb85d90bba18e41b6809b26f604246f48d792b323584079801919cd04262ee85d706da003c23385d90e3a52b41cd8109096a033a135c6610cd21be42eb85d90a163832084c1090e5e39749ec407980ca06f403c41b38bae176456d967d160a2c0a079c4c12b9101e6032800f08ce19a433886730cc2177403c81c503620b9c07982dd0b0a57241b18087098234f42d893c530b21efc6da40f380ca07146af80790ce6198417381b119ee003c01e85d70bba176c07983e9113637c40d98cbd064a1f1c364852304a209348ac8133010e09ac670803316ea)) (q (ReplayFast.packedGroup 6 0xe1a212c6bd2a850f2621286a1054a02fc1b093d72daa39ac1e4823f227d2c0e1b3931495fb142444898f295035b641159499206d24de350962a91ef15742c243a3838e0e8a44fc6832ee518c631892752aaa59822cac0e301e2142203acbb300ea2f0204bc75b273a1df439e85372366227c04b8593126e0d6432b88f6812f14dc8d9889f0b2a164ca79809702265e946894075976a1d6c34e85ad176e27d4486807517761d6c4fa890d0a6e1d3434d98811c9622d4461889d0b2a17242e288990a3e08e49ce49af976a2ecc6638bc10a6e1d7c4d78bbf181a4a344939881177526be39e89af136614dc3af86c90b5a2edc99889f5150228b44868d9324e12bc69468bba959b109c542c7c5227927463ab89d12ac52a0629c8b9490434dac41080dc94ef0a6c1ac840d1725284e35d8631316d08de3ac823691c3173c31288e093eb22e43e888af2b0217242e291b723e127a68038fbd03a23bb249bc53b126d049e08c812693b31b841b64991a43a081c9af498f95621a6415284232da60b9c146911e92e3267c4ff841112ad25960b4983692c30a9c78d49539702104456b49498d1e33324a0d6a1171d23f66328fc0919b4c7c76a47b58f6a3152464c48b1425226e1528423262a225e0da94e090972aec6248e89196120fe33d86fa90671a641c9432f8eba0cba412c523254248a2411c437162d1e360638ee68cb75c0c0db9406803b05ec3a18359081e1e3400e89130cb661ba410c0a506d91fa6953836c8fc71d343f146b38ba21acc32e47e38ed626423ebd673163d1efe23397e48f6b4c7c88d4651a4f212aa18ed2d1063a19423d2d25122351e7e07d92e6800300049a8479780021e5a39ac00126951cc600090ce8e5f00049154635800218d2165c0010595061e000818685b7000416d472b80023562392c0011cad1c7600091508da7000478a411d8002047233dc001167d19ce000960a8ce3000481f466980024682330c00122e50b7e00082de8be300042f84651800237aa31dc0011c9d185600086d28bf30004c7a42d580020b522eec0012909176e00088208bb300045d044cd800213322ebc0012e8115be00091e087d700041f54567800260ea053c001014d156e000967a8a5b00048a54523800260e2290c001257113ce00089f4813b000404e44ed8002523225bc0012c010e3e000838e89570004aa54499800215ba08fc001023d0ef600083bc88d70004a00441b8002263a20cc00129350ff600089e887d30004a1d43c980020ff21ddc00122d50ede0008afc8233000408c43ab800245721c9c00122a50e36000915486db000433d436380021cd219ec29d25c50cd68e488f11ea90c968c19606861f240c6c9430d80025482185c70129b50c0e333866f0de90b9635f9866857b00ac01884d7158d09e6752900484ef10ec590426ba396000407c830a84a34e3480242378ba2187419c41f3877e5d8c22941bfa5562b520d9c1b314ee3e4c0ef8eb6836729dc7f741ab8002580a0cfc4b52445062e21c8b7c829b10cc9194133975633e2097c6b70f49046e0708614821305444a440cf8e4e259204fc09f09e5033627684b681930b2465640b3a4d244e204dc6831d75020e08d8e7880c301844ec407980723fe2030c651076d00f60ee8dbc803303ac3f140038bc6296a000c00100e61fa400088970bae17649b98e0c8003175c33085d90e3a00640008003038a071c01e80b30f3e4f3c68e80b319b900f600c8003007a2dcc70a403d80020714030400f9d5e0d32001c001037a000c05980010032003c23386610bba00f42d781c5038e06c403c809b264a4f1203cc00f08ce19842ee8109061e06ac9e2403d800200640798e0a800700f403c8001000619cc33081c705ce018416e80190e4a003c23386690bae17743e087bb013656bc9e2825122b2020c09995e72986519a04dc6730cc20b9c66e403d8006018404d803c80c31cc438e872f00321c9400081b112e20e342d8403d800619cc3308001038e0b9c2ee85d706da176431c8cf70cd21cc49b186fb073e0b740c54003838a000600c85d70cc2176438e8001000600f405993cf0382070c3cf8d1d19b900f6001800100c203340e181ad19ee033cb9a80c90079033ea2d93af03e6315c62340cd80c2000c00080190e4a1cbc398871d08320e340d6826a8007000400c85d70006033405981c1037e209466c8ce90ab5033600186730e62175c330806105ce03344128cd9074a36342ad40cd800619cc330806105ce000439885d70bba0db41d280cd013655046c6841a819b000c642406183820002001c1c300030064000800300c202cc9e78d47061a02cc6a380ce81932dcc1c6819e80c3006400080c9000638545b9838d27c900f6b9a8cec80070064001879b1c29000e00c8001195e1cc409783a3019a000c33485d90bba10c44b088fd007a550c3e0403d801e00f46b98e191b3e387c0308d1f0956208cae0412f819a000400c80c900061c9439881b71af64ebc097842d2f8a0f42097c7250cd21eec3e0852300ca3842066c001195e032400782b5019a0fa40a6812f109643646b98e191a5e018468f84ab06050536059867100321cbcc27800f08ce198446440cd81660ad40008caf0192006439286710e5e1cc439585d90e3a0334c2781b708524ebc6b797c5194249f469c814d0c92) (q (ReplayFast.packedGroup 6 0x41c40fa8ecb03d63e7c26f907f095209a42fe805f097a12e42598384895341fc02a800d0aa606bc7b2908103d63e7c08981f51d96012c26f81cd0062089c115901f00760994bfc907519e2025425e84b920f641ccaf4845725dd0e1683a907b20e6115c33a4147900a203c2dd85911b210036006907e80bf137c678400d835e3d9484081eb1f3e044c0fb907103ea3b2c10a84df039a36e40b986cb001a143408280891d1e412c18f82ff12ea25bc02f81470b9a16d42b1855d0fee2eac8e98c350e4a202c461897312da0f4c1ab899f12ce20c442391d107ce522c5198384801b073484081eb03ea1b2c26f800d00ae33c2006d08103ea41ec80481af1eca07ac76581cd20ea4c4425484a5001a10ac78c46cb897a12e425993108c8707ec84044e38226295a26fd3a320fd12a678881f5210112061029080835f06bc0d68f9e835f059412b84df03de1bc404094d320f6138c0de8f191b7259741d8906302be3b2c07e8e5b011a037c01c810f21025674254947305da06bc3f28d992c3a366c26e9073056a070c83586431336355424087f921061cd474341af837a3c640d784de895306f478c84df0fe206be3fd84a9035d138e78890812cca15ccb2f44df84ae3b2c0d690711f3e077c27184df09e30d9c0e1840289c73e7c83883e7035d137e53f81f12101087e13f821e895328d41e7c3b120c5094eb2d8a252c1e023426f84e3238e02ba0d7c1c320d502c610a871b21e21d2c38d8f65042a43c487b908103623c640869243036e41ac2cf83cf039a06bcb4b907b0952028432a81cf0096165c6db8db30f6a420c37e84f124a61f6c8b387dd0fca1ff44c583710702407c14580b11dea092cab882b52bb213748c040b186e227b428c86cb0d9a46040588093056a104c45b825327be44f460347b5879e41fc3bbc1752c7113c613983af20950f3e83181cd042a1c6c87890f7035e3d94840969720f612a4050865500a2012c2cb84f11cb606c42cf81b71e323a8c8358da70ffa1f9c1e79167203e3db413f822b2aaa420cb4982b51a3641ca0d7c039006e3c640d78e5a89531294254907f20ea41cc2b093448e9706d472d471ba0fe073484095e32b8615947cf802703a23b2c06e890f0b85195606f80d68b2f36e40b0815902ba41fc8318f651e320454b6183b9075a1c6c2af836289e30734a344475836a3e7a1c6d5d72542148ca2c4241845644fa117c47500520a9421194b7031e0dbc3518b4d071a16acaa9822f098a10cc0bb88e904825fec2788a910b2e22e463e8a9e89e316bc94c8139086605dc211847709e230245ee8bff1696301c46386b50e96173c34389290caa2392278c597117622e440b891d18fa07946198beb018e21b45929815185911de5ec8bc71e5a2f2a223d09306fa3cca117c4230b5611d415288e90456554ca5b818f0d4600a48ee91ff169a0dbc1c68c4d09de03040d68a6f09e216bc23b8e8b09ba0ad43bb8155088e08bcb2086ef1c863fcc459422f884616ac8ee84752aa652dc0c786a300521e1c8ff8b4d189a0a94474824106de0e342d781ad0eee111cc0a807d08ee08bc3da921b200e1d4c1d547b5884611d4a5b818f0f69111ea1084470b821f0c88d4777884611d4a5b91dd189a06b42d787771562108c23a94b7031e554c2d584430b821f0c6284777884616ac23a82a511d209041159553296e063c351802923ba47fc5a6836f071a311c62684ef018206b453784771d1608bc26e82b509421ddc221843f0b8252547218c511e0a1bbc6b7902f11673bbc8c082731e9622cc75447778942030421191dd031e06b453785af1d16137415a877718ae59043e08e43088e4604a4a86ef1ea1315e3bb84a114de3a2c26e82b50f0e1d4c62b96390b0a3d441d591811c8531362118475296e063c15288e90b5609042d78c4e88ef108c2d58475296e063c23b8c4d2fa2315e87597fb0b8131468ee842308ea52dc0c7802923fe446a626c4230b5e5fec3e044778182108c23a94b7031e00a48ee91ff054a16ac62385af2aa623a412084dd056a0f846269641189e08547678ed508ee40ca627ca95153a2a2c5488a4b1519313621185ab08ea0a94a5b818f11d208ac117842328124ce42e08c498b0a43aa623c423036252da5b7c27104e6426a5a6c42308ea52dc0c791dd2aa60a94474824100620a242d580c1169a52ecad9972716de0c4c35e835296df0c4c2e083530dc243aa5a6d1dd0626108c15288e90512041c371835288eb0dbc23a447781d23a0c05b8b6f1e890dbe1b78193262911d658180c108460a94a308c7b231223a48ee82890d461e1c0cb8b4d0066605433d8475260e13f43908476969b064c0cb8b4d00661b8c97c4b4d98f650841a98137020655340e584751f351ea65ac8b4d0f522cf415297b08f531adc21b829d0f5224a449287cf0b562d0c96d8703134d2d365a68b5914f64fbc4948891273e6192606c68d174329245a34b77b1564dea5bac6950f7a33ea447c9e513aa271449c89b48dbb1b7416d40ff81fe4e3a40ec3e7111d0f6604680e901964594b29881b103a1ae4923884f2cb602bc1ec84c705321a4413891bc85f3076417c9652916707547e94839860a132c4598838960b1d0c5824b73a38212fc310c4b12fe112162428621287917d608c94af0be92d963bc92ac967f014c94b4b058996) (ReplayFast.packedGroup 6 0x2d5c1ac89fd13f21b243bf8b2325a20a7421a86e30d72031c9cf9547112a224460e87d312520c14183826f00321c0438585b31c4a3cf42a492768e173cc492c82b52bf63ad471182172b161284aba470196461ae4833939308a629a48e6899d0b163dc461285732d89065631190670d9a07945ab835924b2102c0ca8bd68c47079431193930b562f0c5eb8a11185d190e2a886bd3052079492c86cd0b562f0c5eb850f0aa21af434c840b0f0a419cc308b2310420a74063939f086a3b9c76c88950f621f4c9d88de6832b27fc3c28177032a1b8c59185230c862662371d39f086a223442c92248aa3079436685ab17ae1c6c38581910aa21f0c7db90e507ce16d485b8207041207dc7bf8ee900be400a2a8d25903ca1b34371924f03ca1b342d587010e3606445eb93930d6a1dfc591829d0e6a2fa42a886890e5e307239ad39317ae1ad47b8976b125222444bf9517183a41b4397c7c129ed1c6e83381e5272616ac5eb870113c2231c49587d122191c2e287870183ca2f0a371c7c1210d1b365c681e583ca103c7628b7b0b56312c3a293428d971aac26385110a1119d635a80c715f90bf634686b50ef24b6c48d8913123a221c44890f90fa2449c94988c726fa1e8c53c82fd0e1256ea321c2a329921afca3485678d320d0cbb1822b05c5079676281e3169661940f2856716b21af45a281e316962d5c92c840b0d1a131c2878b552736246c443889109d202b4a648b07273e60a48334567968a07940f18b4b0f0a2d5c92c840b0f421ad476287a9160e159c29194c918961314056868d0a1e13a4440888721f2246c3d1870125b507967628b5316ae2d1c2c38b4483c72d1433a8b4520ce2cf45ab92590816132c0f18643181a2d0cc0a920d160e22dc45d883b1122205c90c81e48ceb2cf45ab9259081619d4c5a8c4523761ad45a98b43302a2c1c21b98d3168d19d65ab81e3169216e4c08464396ae190c5a941e39306261c0f18ec516aa195626588f323b222fc45a88cf115614ec39c875b11625da42ab85c90ee603c428981591559078e265853b167a260c4c39259056a102c0bd9545116e22ec41d8891102e190c5a98c0d16866054583829d086a1ae4063883903c646a498596e08c871a045d045f1818e1ae41828d2b060d07960bd829d086a078c35c91a9018e0c14b7090a101de129418381e506ba09bc0ac89831441165e45b89290e16164a009c4a70bfe004c2484581a74660dcaaf44df878617c4b6144a9881660544c040638eda018c2ec449d9fe23ac47d64481970237fc56b44758ba21abc90084c90d22440221ed0bf001903f607e822487b322dc494911c879f0c4439743858b661612131c76d2426099c87a86c304c60ab424a8cd70976053ca0a400b83c2002a19bc4990b010b2e95a800c842301bc039858f1dd906be0fb894a828f1b8c1654115809a4c2204cc8570395003604c8fdf035e04540a39117001a585c83f4147813206b47ef4115a0fe02647ef81bd1e32070c835811520c606bc918411581323f7c0b9800d0b1e02048a040b181fa585204cc09904223d9204cc0991f3e06c478c81151cb603a4058813fa292318a08ac475013305dc83f800d0162045404c81750b0a163c2a994690d95026608a81c51e32072483180990162470c83541159b72003483f8337022a3d940898e5b0b2e02c40a3813e866f02c478c800d0b2e02641088f652bd6043ca234211a0fe63b4840411582de5b0c08a916922c2157c39241479006497a04cc0e91cb600340718ecb0132195200bd4bd2891003683f800d1fbe051c765801720f642040ff8f9f01e2084411c8f64802f00347ef82111eca051c76584df039a005c0b781751e32418c0868d13100a200c3fc8819133631b483581c91cb508460a384811d95051e0a38f9f0422190c7b24211801a3f7c0e6815901c6086c40c8803028e3e7c0d88d131e3106ee19b8906828f00347ef81bb04223d940bb80c5041a0e1402fc1cd089e051c02f4385801a08447b28fdf02b2038c0e68553224108460dd800d1fbe08440b083ce842306ec1d8849d038a396c8b48371037610cc0068fdf039a36dc6d983d920c506ee0e6800d1fbe038c0bb80c50422082c0dd907105fe412c1c2881910d2203425481850b2205442dd87a1087912a624e907107ce071c8354385801a0e147ef449d9e3200347ef815d1d4200347ef8f1901c607346318f19001a05dc2548f65021e025406281cd103220340c185910cea10cc108849d1e2241ecaf8907e893b15cc2dd8991093a41fa33ac4a91eca41c41039080895300347ef81cd09522064401805e89533c640068fdf01c6073463141bb839a00347ef8a2b03763d940ac87ed1032038c10d41bb837600347ef8a2b0fda20640718385839a0ed48318161043506ee825800d1fbe28ac3f6881901c6073410d81cd001a3f7c51587f1100e017c7b2882d1466407c0ae81611e32418c1cb916880bf0564a25400d839a06bc7b2908103d607d40fb8f9f1d9641c404a800d0fe21fbc403880f1a263c6440e81bb20d500360e6908103ea07ac7cf81f720e2003402f904b20fe05cc76582ff0aa64eac80495fb20f5017e02a84df19e241fc84081f500be243c006855303d63e7c7658095035e3d9408981cd097a12cc83d90752bd216ec3f7859123e9017e02a908103ee)))) (q (q (ReplayFast.packedGroup 6 0x163c2bd89d51e5a360c29d8a30800f280c003801b0046000c03680730a61008e0118993008e007c0e687bd0049011e2dc8b3e804b27fc32a89f6803f000c0368073003d008e037806d044a000c3de807100e624ec3518399003f16ac2954007940601b400180730a5614c427a85af0b5658dc598850d00de331c2c780072ad2003400f8023004a28c44588a18804b01b400180730a56137402882110a1a015c02a80531f06416c86b91d1219239ec17b826f0946287ca36813b092d008e02b8a4d147e214c511401f80de01cc2c780510422015c029876511fe15fc29a801f144601ac4a2401faa4e0e44c47400780da01cc29585310d2e1af43c184ef09ea2cc4286806f0046014402980713162483c003968111fe53d46ba8651003e435449f4007800e293452288b11451001e03780730b1e015c02a90ec8007001c5018059000627cc01280e713fe1a6c02340e7800e280c00189f30d0206340ad80e713a906363a189c481cf0164001800713e61a044ee8a030d521dec028821100da015c02a807101ce0d544ab800d212a0c7c4de91470866380c86888c710f6140c49482b711c9039e0038a03056a16ac4da82fd137900964ee802500e6279433f80e713fe056c4ea85ab136a11ec28c90c308da27120add1b91379039e4f285af138a26d496f89f6800f26f402c8003000e056c02b80510422039c5ce81af0319056e02c800313e6014402b8b9d13ba145449d85b90b0a438200dc76708861c6a003cb3100ae01440388073000e27dc320801b12f625e430e821121b6439c280896c803701c4598807313ee190402889f30036084417f815a80372cc400d861d1451006e219805500a2006a003c4330f0601b402a805100e20c7c0038df70d8a21cc1b64003800626f2010c43b12d5000e010800313fd0086010805900ae01440298211031a094c0f098d91ef5094e129893b303a056c028821100ae063417f896b0d7e37dc37a861314062734683870113d5094e49d968102b601441088057031a0bfc5ce85b512d6421c0038df70ade280c4ea878912e215a20c6d0b70a0242d2010c02100b226f4037806d12760894073402180b260740108a0282b70144108805700aa4154280905681cf014402b8ffb0422014c86381d50a023dea035c0c7121e25ca010c021137a000e02c869519f6011c039806f00a2084402b80030a02163c86b40038e02000a023ccfb0046009489e874d085e16bcb914003804a01cc23e8f8f218640ec02b90d100a2084402a807100e618fc87385ff0005008602c8051042210cc0388073137a231c494892511b619ec39a89f70042298c380863f0ea229aa010c7cf24d60164219807100e601ac01087010c7d00863e786b50ef60144108805700aa38fc30689e714b6173c9458687166e102c02390d120ae140c87f82fb12f25b7421f8020808f0144108805700aa011c02980e70a0213fc7bd905521fe056c17d8c7080d71ce446d877b00b20144108805700aa011c029807100e617f424292f50c7e350c0ad875112621d2c2ff90d101ce13fc79f806b0fca1fc44138253031a48b2129c05900a2084402b90d101ce015482a86fd0ba2008c15a908704da25dc68b80c726de094c738418d80ae01540118071031a093456d97810576345a2ffc5010bfe415a3a5c74b28791d4630b89010e97140487347358866231c49388cf0d6a27dc02b80550eae1cd439c87710c2618349b9473580ae015453190ef262e184c3068a6a8cf727fc02c94f713d627dc21988c7124e233c39a80590eba1a4c33d861312c508ee11d947d146519ee036805700aa01c437e8da120ca19ec1a547358866231c49388cf00b2421c39a8613277625ac0288211018e10cc4638925131210cc4b4893b0882267a39ac75d12c50e465118a2f25e6286202cc3910f1201643e0471b86ce493202cc71b0f561ec43c180591755195602389dd125a27544e6865513790166037807107be01643924021a406257a00fc021003e4a121c8c9f713fe1c6c3a587bd07221ea403780730b1e1e0443f873487231c6c3a587bd0f361ed42d685bb0d2a16bc05f843300de01cc2c78781004a1f6c09483910ea21f741e984b70e0214d44e2873d0a9a227445290f9121a506c64d931714d91f7602b805329ba4c340ca439180aa008402994af07224ce23edc5ad0b5e10cc3c0806d003e0094380835f24da0e941e982330b8207dc10081cb09b6030c16f97470d4a1f6c39e932b142a2954c708a648fb728dc504986914711ed603780730b1e015c02a805300e20f7c3da93390eda4c323e9c5ad0b7d1ed63a5871b0f7a1ea62d685ba8e9716bc3e2806f00da01c4039904d004a11e497585ad1662142c4474735803e009402c80628e5f16b42e0471b937a015c03780730b1e0144869470b8d6a3ab2380c05700aa1b3635d94428d470144029858b21aa3f9430146438d56614a311caab15422aa449c8aae8c430d34664800c8bc3040406145338a6634dc31045518ba21d6467243a3aea24e221c2c0bf19320d8a183c6a306da0a9c81641e5817259ba0cac3a3073d006676285ab003214a42a881e518563cec3e390e5070a438200cc01903ca06542f040198c86496434c840b0b56006435f94c9068602f498086f730c21f0200cc6430c46079436685ab1e62534c5e1906717ae) (q (ReplayFast.packedGroup 6 0x17048569093021641f491d8841109e111c8a7410b9f223f6c5b68f0281ab1d2c3778367113500d6003874b085e1a8473594030b5a0d2401a80851942130425f8633044a1bec87580d5021610bca0188570f021a847358ca10b5a0ad408e8fbd215e425c3c48f3706fa577c51a40d5a15e425c84387210e320ad401f83cd1f0600b41138d3f026e44fc79b8ef506fa3ef4a1a8555039e3f1a01ac5ad1cd60354be890eb006a042e38785c0806b39ac06a892f2fa210bc89e829306920bec01a84ff21d642bc3c086a128061c7c2d685af0c260ad43c482cd039605dc77a8fbf014e019c01982e902160a5c8758f831bc24d1c2de8f370866154c0a1880b100a219c3fc812d02560ddc20b83f710be22e49ef86e2859b0e6c05c82cd036a3e34b6d9659268e16f41d78cd689ff0d243fe40d5869213fc06a43499cd610bc03f8349017a48da27fc42f28061c8438c85ad227a39ac350870f227e13fc1ce83cd02d204c62e090ea81ab1a843c080d506da131421785ad0b5e44f4c2694031cd6184c98086fb210e11ec09880ad1f1a071478586dd09d6270c40644eb89d61b8e5db8bff11a62f2a275c5390b2622dc44884eb17622c3c4d98bbb102a2de2275c4eb16364e7c5e746dd95122a5454884eb151904c6390871905d2200c93140d5885e500c39b87210e3e1c642d686a10b5e44f4c268e6b0f020a5c33c82a505420a9c15186eb01aa1ff436e847b1be6200c1e683cb0c0e10cc22984651d262ddc01985bd0262286c0bb87ef101a205c5c08bb716962c5c5e583590dc5205e29c93df116a22ec45092190a9656649718b7926422e12406cb7d17c22c4c5ee8815178d200e0b2811d01311ff62d7852b2dd91fbe5448a951522272454640979132025a3eec3db048a20ba12fc25f2e72280400f847b008e150429f80bd00dd18be21786a10f02007c2a08a8100d5146e3c087252fce49b228bc75728364ff46ee401f8eda1c92003c74b0ea2007c003830f8b5a3022003c0070b5a3012003c757039a0c3c35b87a3124e24ac46787d10b5a2f744e789d30fba1cf493985af04fe2edc00385c90a36145c4a7430f8b5a2c5c5e58a11315e2eda00fc74b308e1d4421787ef0a721ff400f8d81258e10cc45a88b912561fdc900830f0eae4a54c409321179d0c3e590862f1845007e00f8bc117162f54c0a9287164222e449597ea803f14e43ab92950e7a28b45ca801f136e26ec18747fd97b25f8c2d78bc48fef1adc21b98d517151ea617684370f511fbe3a88beb17ce2f1c2d78a1117651f962d78bb28fbb2f746ee8c048fb7302460287b5976e28445e547a9899236045f08b7d16262f9cbd4892928351e6e21b8b128ee326bc5e247518f7a60723a5c5af28622f945df97e317a51cd611c91e3059a482238dc1b1036a3ccc73b8c6d02362064775880303f2344c7c04701823204da351c16529a519c607d86708d130644344467b8f7a243a32ac4c90a323b82328c1512f0d1906b6c806a82b70a840ad44bba4fe12ec63c463daed24ff4900460d888248822ffc34d001917ee337866701f60eea2ecc1690731106602984188b8f1ce45b045319146242c7254385884e5092001c00307090c1e001830684c7000c131422f800608ba1e4c0030791140e001896089ff000c4c742bd80060af227cc00315e50196001806489e7000c80a44bb80063b0224bc003175d121e0018ea2890b000c63b447d80063e2208ec003023911ee0018ab0867f000c19f43b7800646521ccc00314b90e460018aa686cb000c4c64355800617ea17dc0030c790aee00189a28487000c12142b780061762136c00319dd094e0018cde8423000c25d41e1800626620d7c00319b5068e00189ac831b000c665415b8006333a073c00306c902260018caa80e7000c6494071800631d2037c003181501b60018ba680d7000c5cc40598006068a02bc0031619015600183b680a7000c57b405180062b1a019c0030065011e0018088804b244421287b10f5613cc2cd80232fb616f2011c003083e293a010c6bd06d9007e24385c48037076c7dc4007a2561e8a001c007000601b403985af0a55001e4ff80030036001c3d087c1008e007c49d898900e201bc1ef805500a64b747008433088225ac484899e803f001c00d87a10006007c3e080210046011c012899f127627dc22587570e7225ac9dc8aa3124a255c3e7939b29b64db44da89f313ca1c049dd824923fa2bba012c00706be01540298a71004a176c99c8a5307a630dc51d40258006006c00387a10f82011c4a8802300de57ec0128fbc808f01bc0288053039a534c86a402580a2084402990eb035e401c02f8f828047008400387a10f820d7c001806f249a1db4afd90ba8043001c3d087c106be006c0288053086613e44ff924d0eaa006c00380030a1a014402989dd127627dc1058739042a4d642e3401f8036001c02b805506c24c5498993d50cde10cc4ff8957138a1a3c3a191cf288627aa00dc177000e006c0c8818f133e275401088b91256007a010c6271379007e02b92011afe27ac21b90f512d5006e49d801b0b3e07340bb806f00da01c40398399003e001c4ea8f2d1389007e00394170041006e0bb800700de01b40388073004607340db801f0732006cb398020804706b449d9713086606440bb801b800e01bc02b805300e6) (ReplayFast.packedGroup 6 0x20a40098ee303a23eba002c14b0d4236a437c86f506860d1c23d97390e5e052c8f68004813f11fc9328a9e800b053c3b6842f0d421e042d785ad0f2a08ac24c83630abe14fc2618503000a0db49dd809f01524512115c35f075a45a493685ad0b5e01a6114926d0f2a052c3c08069215a37642af98371482557a034c79502961db43c0822b21263c742af983707020d8c9758069204908ae0a5837d06f63ccc787855f14821602114cb5116962d645a18b47065e2c1a090c00b006a001c3a586a104561be437a812102a705948f641218686472c6d496c30b0a10bc3e98795215a3ccc01c812102aa059c849837d200a475c87490dd1dd609fc2568d6882431614b61842f1b521f4c79980390b5e1e041a1834723960ad40d1941302a611ec1ef867303960484a6f84a121260f0c7c68ec30452403c0d991d7227508ae00580072d8600d43a5842f0d421e048f78b770b5a1a8c2d78f312826054c58181cb25520e3431a82df0a4607cc8c581b3019900fe79894d2801700d4003874b085e1a840058e6b280616bc37a834904563cc401f422b885e500c2d683490d421bd42d7822b16ee62a429585bd09622552115d6a3068e1a8421794030e4216b4ab685af08a62c0c419913f14be00c4054400b806a1d2c3de85af0016021c03f83470a56633a020cdab05c20a041e3403f8e321c84958400b8e96001c01a804100161ef40e085ad007e1704802400b8016042e0da8b02801716bc01f87bd0d42042c11c800b0df20d0c07f847f231616b4066ca7f151229d454f87a91521002e08582150b5e1ef43c086f3071a002c15182cf0f02209421781c5045609a475580cc84571dac79e966c819b0f1c650957480171e0421786a106da0b8c06692eb04820da49b3822b078e0f441ef876d02aa16b42df800a848310bc35082e30f02209405e824f0b5a280449b80471bc24a0469f85c1001741647c0907d00163baa085c5af0f7a10bc350878108a60a844f8834305c6633c1c680cd0ace5d8c975824f075e042a11cc5ad007e1ef42e090b880831d2c0038035007e1ef421794c90b5a01041e9812d04821d543b5876d076616fcb659005217216fc23f8f811cee42b407482391bde23ec54f83e31acd09063a58007006a1ef4020812d085e1e542d685af007e1a843c082410396175c419846b08c602a2149cabf17ba145c55d411b9dca046c739426182363baa120c5f502da15c48158119071e11ec17486f32bb6140c23084c2825b516c7b998ce80831ef421794c90f2a16b42d7803f0d421e040968453078e04cc3b587e32cda09942eb9621021610bc2298041073a472c2e08edd1c9a40f4856909306f629f2099d1571a7e0ba2096c7bd085e1e542d685af007e1a843c08367160620cc77b8197227e1bcc096876d0b7e116c73b877121ba1384862412d86ce11ac1e6822b00ad00fe2d787810d4204b42c78d3d06864e8c2c297390eda1ef401f97d10b5a007c29f85410a060db431780a900524c4c2299170807f1a84096858f1a7a0d0c9d185852e721db43de842f2606114c1b383cd048200fa096c5850eda1ef421786a102ea04b4018802906d2098409983cd068608ac89f8452825b05bc0ba8085273257dc2c287bd085e1a8403180c10a56161405c806b01821db49d186a10f021be41a18635025a114c9818133092a59b2096c5ad1606166414940638eda1e040e585ad0f2a029c2eb806b07d100d6003874b085e1a843c080350f7a1bbc0318585273258e40b4816f0eda28040ba8261025a3bdc16681ca84c30a8c1b4979d05c504b605c80c10b0a1db49d1878100d604b401782610e4216b4149962119a2117cac392fd13490a4e2e0858284c310bc350878106c60f343a680670c0e53aca488464825b01ac3b6878104220adc0998033079a1d341b786072b0e43d422940638e9600d43778007085e1a843c0806314024d9c09681a3003e053c12fc53f00d602e41c841a386be02fcb6196230ce504b637786a106be226c0d1842f26ce1f7450085ad0b5e02fc37687bd056a1e04085812d074a0984a64845304be175c0d68fbf0ed61db41cd962f0b7e0204811829284bf5324229835f03461f7437686130396450441b80810c7e1dac12f83d10b7e181c76e90d30c45098644d80bd017206d40e082df008e18cc1a08377096e01ac1304377a53a48a21a0c453251e1db4130412d838a40aa085d26d038a532406ac4532299018e3a58007006a1ef437686ef0216018c09680d5059b1bbc3de842f0d421e042d68795036a175ca6494e105c21dac229828d22ae0f1a096c42f160604b4166965d03825324a70804108a616bc15187e31a960f1a166c5ad04c316fc166412d960610bc3b6812d010e18dc25a80410afe02e4399806b079a0f2c1308452825b16b42e0876d0af615f42d78733079a04b430340638dde1bb43de892f0b5a018c2e082cc85f70a8c26d836c859b0d048028f8104723ee2096c7e30eda60d2031c42f112e1a843c080a7125e56842d682b5054a0a847df81a708a60eec092812d0e9a16bc3f18063293a16fc149c29308fe2c02149d00521a61c6a096c293085e06d4020410babfa16b48b4874b006a1bbc3de8007085e1a843c080d5023a042c0b28225017a17047a1410b800e1e04350803522d2035408e874b0dde1ef421782b50936))) (q (ReplayFast.packedGroup 6 0x1a43508007085e16bc00286c9017a018c29480cd0c720d7c06c844f23a6161428590de81b3001c3c08725085e28041af8069000a1b2435080bd019a18e42d7852900c633ec06c87b12b3a0f4206cccc521c5033605f93bb0492442c14882e0817b001cb6c8cc70b5e001405c80bd0a3201d403583fc817b001c05e8249038a06d40e0842f00d200143648639000e16bc1b882b50f1233142948f2f200242a47da815d09c902f600381c5085e3aaa034c42f000e16bc00286c90ec61b04034975b0c22588425a93892d9a5a6c98797d280d3001c350842f0f02001436485af0b5a01a4a53826702164d9c3b18cc70e4a5d2c29a80bd042a070417382e1054e08cc03580750a32172c46288c124d646cc9638bdd27b62ffa05ec00500d2529c00387810ec61c9447b85350b5e5d2c21787dd14021a8436485ad017e099c08593670d82331c1e482b5017a020429981310c12184c09b82e705c20394153806b00ea1a0c28c814103960e5c06696c301b20734699811a82831464a5386c10ec6175c82281cd0236131c02e8141116e164c5ee41418a321a0cbf08d33179504de00385af0f021d8cba587252bb614d41af86a1085e001436485ad00d2529c133810b26ce1b0466383c919f602b405c81b5038a56ac03583a524da01d438e83b50d0614648ba84c50b16601c2748bdd1572212ca2a8884826302fc2b58461254e151c1b6841b059e039205ec763008e4cec05e856b08c203942a3410b8ec602fca4a94210506011c8bf810301ca1c94ba5933b0ad65072034c6c10ec610bc00385af000a1b2403480b32eb6184425a962127125b34b4d97d281670ebc41740698d42001c67d80bf000a1b2421795850d821d8c66385ad079216bc3c082490e4a603c2eb8069077e0ebc93681bd019a41840598b732bee180c0a090dc819b001c21789ef0d4206f40e286c10ec6331c2d780050d9224dc037853f08c2161403a933b0c12146425f8f7d1f621cd47fe40698d825d6c9879442800f001cbfe80690216001a034c00706de001436480cd085e1e0477b9421026e525415286a105d20a2402381030396063c1958068819b5ffc00340698b5a001436487c50b820034a4a94210b1e43aa003c007019a0c3c066800717d6033400385af178a30540348c1f0a9e2f62034c42f182a00145e286a102622c940348bd8826330540028bc50d5a195445b9238819b03345f3842f000a331c06685ad17ba16bc5d98b7d0a321a0c264877d0d921a8402d8bdb04522f84c718239026245b211cc4c905425f5454693cb116e49ac4439783224613a2114c005198e2ecc5ee805b17b62df411497d5151a4f2c45b86550d562f1a114cbb316261ab432a88c52f1104c6356829d11c103362d68cc7000a0334098822904722e0402d8b7e84731a8400280cd045204c4663851925be16b43bf823916962ffc5f683590e9a1d6c29b9875259a14c211cc005198e08ae28c97e0845304c43418cc70a3226c42d697e10eca06ce28c8c010d822f2c2e2805d118904c62d685af198e2edc090d801176103362d78bc1171600142d68cc7180a03340908b210d5a195445b928717a904862178cc7000a1a8409840cd885e331c00286a102420334098c06917a90486264877f198e001428c86830d5a0a7460d85cf08da222432e411982d647b2034c51909921aac9438069116d039608c84ed0395033659d854f165d01a646f88870d0613a436a80ad06564fa2031c5af209e0012009c4392c0d001e0038b8b000e2d542d680050d5210bc3508359198e301400984c90d0614642cb888711be1954274982d16ce02b419582e7052e3494388870900c1004e2d78bc0800f16b4002800700261d5c0319749178d018e3ab8c8e806b24a446f94e50fc9004e00387a117c20014364842f1509001e3d080050d9210bc00385af176e004c5428bfe80275d945e5400b8656604a003c005085e1d5c35487a10d921f148d585af227a2bc2002ccc7085e1a843a58007000a1af4009968b00160a3436c86db227a38142d6813080271aec35f86bd085e1b8473585af0b5a170400991692f8a42c484c8f3906fa08a2009c6bd085e1b842d685c128060d1c624871f0e321aec35f80350afa160c13484b3187d002e35d86bf0d7a10bc74d968b1a7e002c009876d0b5a06d42e08b0308a60f441e387330c9100d63b6871f0e424ce432485ad2681002e2178e9b0d7e1af400580138b8616140da8b0308a6027c85c400b885e3a6ca3480b9017a19bc8ed968b0d761afc35e86a10f02052c11285ad038a06d42e08b0308a606cc009800b26ce01ac00f40138d7a1b7cc548f3d01ca500a005c5ad085e1bf400582470199002e2d6814b07be01a2002c74b000e00d40058121000a053c21786a10f02004c031936704be007a031d6a30f2a052c2a484af0b5a16bc351814f085e1a843c0916900c602e411c806b0bba0ef4c218241059e0a5411542418f020db494f834e847300c417d4063885e1a84a7082a300c508ae17082e3292202f405c82a30a06011c03591b0802716b42d7800700161d2c01a8121000a1a8c0a58553085e1a843c08343068e1bcc8e585d908f639aca01913d309a128425891692f8a1c7c1a7849b2d9e5ff41df811d1d7e072c05686351f1a131478587ef101a13ac80382191d7e3f5c5b787cd10ee) (q (ReplayFast.packedGroup 6 0x428c16b800d027e44d403c807b216101e613e827b00f242ca03dc561214e12942a98feb01e200bc7b7807b1e4a055c01c92fa827f00bc7b78feb0e9e073c7d39695216101e63bb9088809705cc08a80b1215600bc7b7807b1e4a055c01c804b035a07047d38e6703b6077407690b11dae428cb1e8d751486429c0069089094a09ec8b380791012154c0a14115816200bc7b7807b1e4a04540428087096613048538d13216642ac0178f6f00f63c940ab8039100a20243fc813f043e42244c5837107bd04fe07880ed044e3faa08ac2eb016242ac7f580f1022902c603d84bd016204fc10a9646827f12f41758fea816342c40588105204d02c67f580b12d2e00bc3a78115805e3dbc03d813f1e4901ee0de90af02de00bc7b78feb02b201ec0d881c51f4e399c0e780e902c608742a9881b08d257ec92390a5130a42aa03dc5851fd600bc7b781b11f4e073c08990b102de3d0485381590aa617944028809038a491c40788711cce023c03d95cf28de060426e86910b220a6c2d8913d2fda42944268ff7130a41e4c5f40b181d20b6c733406588aa5d5a017d0b1005e07c40329089022a3e9c85785651afa3c940af963d214e013caf890ab03ce01e40588e6683cf422413d827f20d60bcc859407980f240448524065876a41441d890a300ca3b5c08a8fa7005e07c46eb861503ce089e0e08e6683cf0bfc0ef80bf1b2e289415a87f1105a28cc818953b1fb217b411390b304e6530208ac1ad005d019612b802fa15e578c01781e7040a51a40e5402fabc63e9c7f583111dae074404a8313214e08ec792803902ba043c01783b121460be4835806521561294af487f10ff604ac1b89633076a42cc08a9050805f3fac18990a704763c940ae80392bc63e9c76b81d12ab605a4186831121120ba48518933005e0efc0e59051291e09c485295f1094642ac9e687cc862705a418685768477578c7d38169061a5b0c9aa81e7039a428c76b82e9076a45a4234905106e20e5c85282ff2c5240c485985e304750ba604a8feb21120584750965305f2140417f906b21560ba4828431181d2038c73396491dad0c362b290ae861703bc74842db81de038c8358ed706165164a3482db2b550c2e07884f721550bce1b290ae85ab05cc2a441e185aa0784b8742e985060e62171c0a50b510b6e1a18529000a0ba417987c305b62efc0028343185607341a18bd306860b8c48d8891110e1a3417682b50a1e131c8938a79185a1ad428442e38d1a53145f242db800a0cac16d82e31236237c5e186810c862ec2171c2db000a2f0c4368bb285b7101417188ed11d6222c16d8b7b1106146434181cd05da0ad41858ee914f2449a185c0c50d950b6e00282e311da1f3c17d85191c06381c34182db216e0c2c26390ff07ca0fb485581b71f6d0c2e5eb939b17a90bee35486ab17b10b8e195830a85b7146470481cd05da0ad4195831106263ba41718a7905b6131417d88ed06174794c1686a917b10bee28c8683110613a2179c2e9000a0d0c0e682b506560bcc5e18bd705da0cac615868306190bce00287b9039a0bb415a82f30d020bec185830d8c8623b447588831116449c53c86ca86172f2c9c38bc685f72ec42c38bb285e72efc5e98b9718050ba6195834305d2001460942e9981e2ee45e691e517be414c47642e39cea29e477442df853a5422167c91b12520c2c8f542cd8d5618acc4588ef11da233c87f87090edd0a5e26386ab0d06221c44888df11ca13a494982f30c850a56361826721ea1944194849501a60842148cec7292643d432884612c490a3635394fe850338dc71381d51c89093e2a28032846b189411a85e682f310d4265817b02f21c4438187090e265d6204bc905012e240a123c0c12eee0e741234141828216bc127425f800a2b92127cbeb27ee4db4619419d831e0672123c34305425a9a120c77d08b108e6944887511de349a114c7c30c4106962fc87cb0556507c35f843f09aa064cbaa8032828308e444e81a50452178c0a0874931922faa11ccbeb178a47648d14229978a63845f541a597d624e45e2414196ba2da45b5854f16c504ce35588e0806b109cb398b13006a2facc23800517ba2f9c5698a8d0eae10ec098c5af22062eca01ac0350e1e2f9201ac00517ba050401a97dd17be046c5698b1305325f7458986ad0b5e026c5d94035884e050401a813117c216bc32d869b0e9a1ec4aa997051caa4d841864131826604c20a0c03517c22f745f58bdf0fca04de35484c90caa165a01ac03517bd04ce21381a482631b241a6800d02374adc5694035806a2f745f58ad3178e2f9c39d86c90bbe638c33f877d0a2a1aac26588e10bce0a6411a8d9518d62d1a01acbdf0d522f9cc6a86250069042ec008b7c819b03345c6890f02161ef45c4410b82162e0c28c8b812fc22df2085c5ad171a03365c580cd1705036634a83cf0ce21bea066c73926862dea05ec519136102e629d87e080c714dc2e887611c8d001e0a8918727464c0a002c0050d921a8400380630f8a33ea034c7470bd2152a031c76700d2001c21786a100c60d7c3ee80b90d8a1eb409981c5074902e62178069000a1b243c080070b5e1a84031974b0c7216b439287dd22ae0db4231974b2bb628043648529017a136c01480b904d20b9cba6833f11ee15ac26140bd8fba1c948ab87e880c7) (ReplayFast.packedGroup 6 0xcdc067412f81563a7a05cd493180101465ee8bb317d62f9c5a3868309921aa439f8359000a2b4c028829b081a058c128812f17c22c4c34d874d017202ac5e3814d17c502e65ed8e9f01722f8a028cbeb17ce2d1c569818b2881009e016802709da01420fecf6303fa43321c7c76111910e363ad873f06b2216a1bdc4a308ae2a1a1b2cefb20150d8610691250a41010e3c787910e0a1c1c326804307e90d763b684cc869f2f6c5e48a4917d90d068378ec903b23f72180c11b17c90b860ec815d05f2002445e42b78abe007a14ac73d0eae045429c8c3706ae28b41e983a1113a5e12030c73f0eae1dec29c98d500c24b0a149c5370fc10186388871300c10986a7692bf0ded094614d85cf0eae1dec472919682671a0c2638132847b327cbf08cb68347146434185d10c3a1a9c4d88c95174a2be45ee88ed0efe0a6c180414da0f224a490041358a322bd2096c4d900650416b6b822e81932c94043c8c7162101f636c86e506d901de018807d00ee49fc8b18361080e49fca9a8787088243ac1a0919c80fb01dc6298361006249fc203916303620e84b39813103fa4cda03bc03100fa0d84a9a80bf0f0e01dc0d88403080e52dc25b86670cf20ac40d78295010501de03e807703625b5203bc07d06c24edc018953506c20e7c082808705560ffc18180c901fe5cf42f780770b62176c22082e121aa058a082c07d03624ed2043c361056e03e45ad927922c501f64888361074a01f420382ab01fe072a03ec031017e01f49b491632dc65cf418181af2c4e43ac2cf818f0b7d01f603e859f2a6d01f6875807d0f0e02fc1b083a105ae0eac1d883711f0e3ce488d943480fb16141ff836121d6100492a4031acea0414043816300fa00c41b087872ce628040d187a50299041608294d3228204d2043c163006200942df859b00fa0d8405f87870336100c0d5827b037a053203ec025006201f43e091df0fa501f603e86e700620d7404389fb23be5b0c054825102c502a695080fb0ade036a043c07d0dce1bcc36f802500620d741b08087025a5b0c3e083d30a1a1e1c66381b10806094c2198671006a180c0e280a923a20a4a096c5890362021a054d07d1cee42b41608260810f009401887c100fa0d84379835d11361e1c2d786d30396063c72c842124a209441a7407d8dda1b7c0128361037a0e84b3a812c8063009403e80310d320d841b284070f0e1bcc395936700ae007a018c36106ca101c8b1835d017e1e1c0188527010e1cac2d295370b3202a42bd853f0355021e01885272a6a02fc1f585b0806300c403ed53506c20d94203807d017e1e1c00f83eb04620dec11e808686f711f42d842318f0e007c1b0840722c602cc1188087832e01aa018c78706ca0d8420386df0dce029c39586ed0e62169429580a908b6021c0d88031278a0e921bbc7c114b10d9605f81ae80fb01f40428131026b04d44fd435d86c20b7462e83a0856f0a3c6ae421d85ee41720a6c40721aa0aac0c6413187b60f7402340d3829a1272055c21d0ca243d415482ad06d6334204ecbe716fa1d5c04e8be90e7244242d38f57081e0f9c5a3940b278e2ecc343808917c102760028ad30eae02745898437026102760028ad305361a543c087570efa1afc1ae8b470e7e0d6403085350e224aec5e384cb0d6a1c2c1ec8177134223945d9868b17c21d34bbd82b701a60274055435d800a2b4c3c0877d0b5e079c5d9847517c509fe29c8a2d1206227439e8c3724e604542a6827f06b20d74a5a43558eba4d720b1ca93151a0d3c54e874302c62a249a18a8a869f2a4c1a78a9b06ee2a7c1aa8163151a14e41b296af0d7a1ef4205842d084e29ec53f867b0fc6607c53a8a97086615421b2ca8d06ca2a621bbca8d02c62a241aa8a9b069e1d5c29c988d258d0d560b18a89151a2a542d6932115210d3e2d68a9082c716ac5458a8d069e0d545489287117224742d78a9d10da2a6435e802514f644540b18a7286ab2a4454f8a8b06aa4a1c45c8c7d086624743a18569233e102cb658a7286cb6004545434f8b5e16ac5488a9d069e2a6454683650952443c489886b15150d965488a8d153a1d0c53a8c4f15164a1c3678ef31172119c539891d2712419c88743558b5e2a721a7ca8d0b5e2a74436891323b216ac548853925462a2a1a4c919124e4d5a1a3c89d114243e448c9356845b08b49e2427784ee30c21a0c59f26821e5a19fcf4f1c663d4c7ac8b911e910ce634b84fc80431e0c010432f893e61c2195c6f50d323162194cc1f18122fac9908bc486272474188c75b13e90c3614d841102f61e4c49e83f511721c1c48e8a46860f05eca1482f38f26244c8ec893c85d31ce44938925119e1f3c9cd8d9285970d3416542e1ad86504c0e542db8862496401742c38c22589430542958b360142148c08100fe0414081934884f702fc25b926c84e7432425190d684e3455c15382110799091e263877f053a4e7c35c88e2809f04041aa404d809e013482a423b8efe3722113d817048d06fe0df8bf480eb16bc03a421d88960a520f3c35f0521069e3968306831b19dc2fd4163831a08ba0afc2e11cc105663bf8338828705b4815413f8f3a39ba08ac77d1be902c67ae82c31c6d01ee38c8a0c805f00bc8574079a33a072a025c4ed034d00be05890ab005e3dbc08a804b1fd61d3c0e781d71f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x237c3e4988b0da221e428e848e81b322b444c889112061dbc3098609316e120cbc68bce80c7001c028800f00c20ad41ac877f06e21cfc5e98bf50eb6018c2db8c0301b2308436087630222173c60c98b70c265c342e78c1917a6514424186112aaa5f9423386cf17c9044629d875b06b21dfc39f88e7115e514424197f10c26056206cc53b0eb6174499482f080c701440078bd3000e2fd41ac877f0e7e44bc610806317c9001e028800f01b2331c08883d30b725f5422780068223003c02880610b7254f406c97d502222c7c5888b1d0d0a14544d88b128223003c02880610b7254f406c8359089e602c32f811b184216b42e8875929aa300c60c874d02222f9208dc73f00c21034028800f0b7254f406c980b0cbe0a6c1ac868511a20cc4424818b182e08cc3a6918b238a0e9c41e40d98d826032030c061000a2b62030c051001e1cfc1ac8061010f001456940618efe01843b285b92ad600142d68ad115be600456b4061800a2b4456a8767089e23540318adf15ba6004360982915ad014606c85ad023601445c0806116f90146002805101b216b456b806115a5014606c811b0b5a0dc4007808700c202745f285af00a1021e1ac80d9010e00142d6800f0e7e0dc405c8bdd0d361d340978c0102820a4c5f6414186e21cfc00785ad01b20014043844b18b602e434d874d025e30040a0840d05360d643c0876d179648043f08a11124a14d45db885906c65dec1fa821102ee13ec970414193824bac5f686130c7904763bd90f9272a1f62043c11d023603643ab808702821fdc5844087a772021a0a0c0d90b5a208c21b80611625047608d80d90b5a050408e8823170104760a080d900c21e6c08e414181b2249442c811b000a16b40d1806116fa216400281408347299c5c04141a9c62b4a08ecb7d0237611c00741158aca44d206cc5af01b104463be987c81b303645fd800f308e305400285ad178a045408887c5185a18840d18519015608f208ac5ad18120dc40a0411186e2001406c8bfb0eda04442d68c09001e611c5c783590e9a18c4613875917b2245c5f541118b9e174460f8a13184d03660079847171e0d642d68c09182a001439f83710eb616bc5e2932300b6173c2e88c2d183e309c3b58a12801f331c2d7811501b204440b1800f000a16cc3648fcd023602e45e58bb70d56131c77098be82371b247e6873f023a5f84090400f8b5a044408a80d9000a058c007974d04c2046c62098012285098636480052e9a0d3483e800d2e9a08543c095f701b643341a087950531003e133811504c2003c06c42998abe06aa007c6c90532402c2d680052e9a003c6208fdc85331b24b2e800531be4e642d6974d188241f2130c0d902c604542c8826084cf044406c8163022a16cc130811501b2044400285b30eca0dc45ee80b915ae2f2c34285150b9a26c44628c0111be1b04c5198b684c3001439f811d3002600c0bb817b070a2dea08ec03515a62df45e3868506b205ec206829b0d56132cad187110e121112088c0d902222f6c2d68bed30022f22088c0d90eb6044439f8773121a1f44bc48074822316bc2d6800501b2045408e8795022a036400285ad023a1d9c2c2816300ea14643cc8111282e03342e288c3118246cc9e580b917da20d45ee41118d920dc43c0834d2266044483b837d1b821c0478b411d8d92243c1a691330019036606c943102c604543de85ad0172001489e8ad70b5e109c5db8b810d2219ec3f18b17180217441238bca81b3058c2c8800504ce036401a8ad316fa0d6414d840d27c2217c45c93cb0fc9036608a86bd0f7a1a54002837101b2568433d8f670df612bc2d7930081b314e408a800502c61cfc1b8870f0cf616bc08e80d9070e1534264889d161e21545bc411d8f7a1af43b387b30cf61c3c29c86950b221e04aaa82610e9a632c1598021098a164c45a88a10a96119c97591a7079a0d8c2b6913681b3058c08a87bd0d7a1d9c3d98781303e03642d784330e1e164439f811d06ea0df41f88b7926424bfc3df8b84823b1af43de86950532124c3c0811d31da3e8476681d11fc10a669cc81c32e664212133c00502c604545f28adf14ee2e2421389ed2e05062e3ac818a822b099c08a83712ffe00142d68b2515ca00d460482990efa050456685af178a1f8c26491a30d2251946134267800a045454f811515ca2e3c206835905362fac5c9830e847316b456b411582c60454002823900c216b42404115822a16b42d787b484732df46ff8ad2822b164401a80618eae1cfc61b811506ea0184329838681730e445ff8c0504ce2e0411c8c090eae0b145f680b90e7e0e6205cd28d18061d5c30b80b918022c5c35d876b0d6e1e8c493945500690b163ab8c35006a2a449468c03058a184c30b80b918022c5c3b48bca858b62549fc423984ce2e0415a8bff180a1c3c3b3839b18060e7411c8b1684cf0e4415a8c0517fe099c3b3839b073a0b1446598a725790e765ff8c050c26639430b8c03180212bc46a8da924ea041cc50439b8d162ff433d80b918064fe443a88ef31162f2a133cc050e7e3024133875701720e66a8393f88173184c30b80b88723001456b428787360a1c31f4337875e0b0c23086108283050460f428d8d7e20fa133c757081a0d642398b1684a30d3495e800c83171874146414d86be079c76390f504ce) (ReplayFast.packedGroup 6 0x1bc3e084290d321dac04183dd072e039423d86331e6a1bd2072c00501060f743b587c10d3202fc1b886fb25023dcc098810101f6170ca648e1708a6027c3398f7514b250d479340838ed60d7c93696c3190e457a037c00507fa01bc3b387b70b3616f2037d7970d7a0ff43b3823f0492091422684291402047c03794d323da089492e81bd010249b419b863e80df00143c180bf07fa1af4bcb844d08521d9c11f8a01023e0394122869903c201bc2a18fbf08ba072c2d8847d0105047e00286bd0f061a6438e80c10b62118c2a2812c8107001404185b1058e1c92088c0051825042e0028c0681b3001461740bd86d25e7205cd2d12542590c29480b9055a1e1439540b9a5a24a84b2185290b820ab43738020813b0d643bc8927124a23e43e798a48137132c88a891b12262a3c5b24087a9b6246c46f88910d021454a9591790e22265203ac0051ead01b60028941186501a600282da80c700145fc4051833a069201dc4c70ce900d608f9716801f00143e182ca800f0d3421e40058b5e00ec01a800f000a01445768aeb000e1ef43ef8ac480a300d40078005198e018c0288b7515c200142d6800702422b22028c03b001e00142d68aff01b25f8201dc00f000a2b4c2d78051198e08ac0078005159d00d60288035001e001401d8ae11586018c216829480a3003c0284063801e021a01ac25f001f00ec031800f00d22d1c5ed8be717d616bc5d98b75178e2f7c5f285190d2216b45ee84c9006a2df414d877d000a1aac099919101362f8418082c11dc25f5442e88b70a5e058a031c00f0f42018c2d68bdd17ca16bc04e8bb280c7003c03186a90d0a1dec2d685af17ba2ecc26481370a32165c44388df2f4660b415c810a80c72f7c007c5af1886003c03480630b5a2fb45db86910eda16b46028bb700da2dd460180bd036501b62d687da80c716b401d8b4a801f02e40078075099214e40348cc7084e5ffc01d8593116a01b45fd8b59026a018a036c3670e1e1d9c22187af02221e54036411184562fd205cc00f00ea36043d0803b084e611cbff8163087609dc14a8b06801f003c05c803b167a2d543ab827e8173003c08880b8825f1d646ee400f8222003c5c7842d052a2e2a007c11100d2003c5fd842d052a2fda007ccc7022201d414d8691099214e43c0842d025e05640b181e70b2622dc45a888711be050414a800f18450566264920d116e22d444388df071605062648135185a146493784e7183e119c9758613113e2f6209ac8a1085a1db405f85ad0d2a30c439e8329300a146a097c6910b5a04bc04f81631b0205ec592817908ed04be264842d017e14e42d68593116a22e449580630d2a04bc1e98135186248fc1944135852a5fac5904063800a1f1403182950c41044666380750d2205040ac80bd026a044445b93e2822301d40a08159026a1a4405e853924d6373408892c6826b001c09a415982b217443488c2917161a9c14d824117a905063b38075099214e42c988b7028205646148c230d8201745ea415996ea00ec5aa41418a7213242c98007264208ac088813596ea0486bf18b44822322d4450873d3192119c00388cf0ece30642bc92eb0c261dd408883d30a3501d601d8b43085a01d421680bf0d3a2f149bd8121177d04be1af876d000a0424922839f1a7e4cf48ac4075852a2f02034ccc70b5e16b401d806916962d1c5a18a83264222d45a7869b0e9a20d45aa40698aa616b405f842d0b5e01a403a869526f61dc496488b5013a04bc1948835186104be99092c9117224ac14a8d1118361f8c611409d8b5a00d45f58b7d013a25640b1407580d216bc05f812f00ea4b2409a88b523b21a6c41a88bf2f1230a203ac5af0aa601d45df4135a642016c60c412f97ca016c5d940698b5e02fc2d68bdd176e01a460185ad180a4b7c5ff869b106a230c65f8bca80d300142d68ad70b5e2edc3488bdd0a6e10b405f937b181230143bd875f025e2ffc9788ab308da01a44528357046624340ca83d31bb904be2d680bf26f6302434a8bdd106a249c90087e31801046e4ec82e6822300ec5a9410b91b22f8206ccae9026a2b9c28a8aea81af19e433684d909ae5d5410892830a8a0d8a05cc03b16b1009e013850280c70d3485f87c50019018652c9305235d014600282388077001c5f385af178216b460291a323b222fc608910d17a900562db80d6801f17443578d24800f003c0038015308e00ec2d68b8080772dec5c4810b170500560288751001d001e028800f0ea2331c007805100c2001c0318685002a00ec2c283590efe1cfc06c80b902222f442e8861d13ae2f1a088c5b7265a29442d58bbc81b3018400380630d0a005401d877f0a76016c11b85af177902e65e5932d180100ee5f78bc917e614544d88bda802b01840318685000e014400782b5081a0a6c1ac877f0e7e0dc42fe86c10ec602e401d8bef138e272c5e48bed0d5614542658235059a2fc4c5b8613311623b4475885921fe222c1fa85d30baa14140bf817d002a124201dc00f00a2018c05c803b198d02e63609828807700ec02887630d82018434282b50e7e0dc45e580b9316e184ca7e403b8eb601443b186c10bfa001c2c280610d0a0ad420683590efe1cfc1b8853b0222338c32b85d30baa193c222817f02fa0364a28855909065fc430886132aaa5da46c2890b0076)) (q (ReplayFast.packedGroup 6 0x12146168bf525822f4a153c27502c50a5614a8c02837f30d41989675010606fa14ac539062a069213ac1a5052a2e2413a8c03270e05ec00e830d054e2efa13ac295171209d45fa81a5056630b4a0282cb0bb62d4a159c27517ea0a545c481a50b6616ac5df868d0bb65d345a9986b163d0a565e981a5181e1d0c14a9343177d0a560d285ab180629243478adf045e0a5420e87d6852b069414a8c03270e2efc5e98a4b1de630641c88ade852b2f4c60781a50e861ae406385ab177e4b1496d427584ea0694616829518064e1c5df8331171205ec00e830d054f277c5a98adf0d0e022460c4295852a16ac60781a50e861e3c48e87d11f9a171214ac275034a30b43a185ab177e4b6c9a98919183222849c1846706622e2400c9389072d09d66078537034a1d0c3d093650ebe54c41a48c031156155c0eb93c70d1a09562d582a6847f51a411f401d82f6007420783590c9a192c1fa88612e2908f60e68255260a08f488d425598aa08f61d89098843709d410d4239a8a60362116c1f5286d05e608581cf042605e41244203811a289410180ae83cb0574b0441b39f9e3f147ea8fd1172238f204dc68f03662d545ea809b164106ce39c83130f1503e618180f924fd06be4cb8bdc83470f549d241599f8207747c3414181d6411a020c2d5008101ce61a8068808305cc020939680db06bca7d4041845a1614036982502e601cc6b783df0b1a30d403480d5081607040204073844608b42c2806d304a07941e98215017e070c0d186fd00e612e4b9c85db06be474c2f98255036606e406c8141052a08f44538158828304d445381408367331c0d9873904721d5c3b988cf069108e66138beb1986307a0d1c3d3042a176c66382b3034606cc39c937729b506ce602921717cd068e66380d9034604dc14a810a834708e40d1980103650ace6148c2d180630dc5f242a7977e097449a8bc4845b01b40b9806f04c257dc35e8225301616120f2c1732c71039e35e86fd0dea47b4a2e921080db0e640368173044a113c06ac1c305c501b61c9858501ce01b40b98399044a07a437880d52fa202fc2058a43086608541ed813107520ecc1d7844b06ba2adc16084bd0c1e160c39681e5045a0034629839b23b6062a116c32b2929079633686c70dfa31640f2832481cf0e6406a81732bfe0892036c1730732089406a95ff2fa201b433b82a7064a1612036d7d10cf2199c205839901aa05cc112839d03d20854036919b0b560af407381bd2c5237b4bab822d074901b6219806d03720444193810a80db254c036832705650e6e95e839b04510e762198215285a5b5c1ca8449092e316425d8229001a09441cdc32720350e661119398872f104456f4393abee5854227826087231a7c11742ad85520ab4127438b8106439211fce971d1a3a72118d10f22de4a1a035c8bb123e265a00fc2a50f0e007c118823f00d50c9605f84b7075e19020d3c32510d9014e2a08053034d0e168d987cf31a24a8a10dc2bf0231078e0f18b4a819703c410d881b248e02341c280ca870f4d5442b856d03550e16287965a86ef00ac9524375862650a21b4c73b0c2e18f21a3c743068e15321b1c7032759009e34c8783004e00821a8c59b0e490d3650592da859b53cc6a79774859725a4492840f289a485488941bf84520b2c128834d001a06fc166987a8683066c58143378ece4f7207dd04901f6437a0ecd03503b23f1a198c06f27810ca62688120860749fc1a88302861f070c2034301883e01da178c2c7260a1022173c53b254622d445585c728a20bc45c342ab85565bdc12c41db9f823e1c0ed8ef085c7098401742db98960972166c7452a610b2e13f85fe858f0aac9b542c5892a3c8a160c4c102ea011a127c785049e000a002c00530d901e60028078845300141144019800a00620f1c00503c50ace0029028853300143dc4293800a4962148c0051e750a1e002981084ff001495a4277800a2ea2133c005245d098600287c084bf0014571425d800a2f0a124c005164509160028c72848300145a0423d800a32d211cc005194908de0028c24846b00146604233800a2eb2115c0051951084e0028b8c8423001459c41e1800a32020e7c00517ad06e60028c328367001464541a5800a30aa0d1c005197506760028430832b00145ab418b800a16c20bfc005187505660028cb28283001464b4137800a2fa209ac005193904ce0028c90825b00146344121800a1d4a08fce431c6a073c71c411981d6495a080ce49042503ee256901881cb167c85640d583ee4502041c0050f8501be00287c680af23c406e853d05c5013e00282490d3201bc214804f0b86015c93687c101060a448a04083800a1f0435f808308a6027c85e4057847e013c35f806f0cde10a41cb96c3229a015c2298083800a1f0403b405782d606e48f694e0809f0014214806f047e1a641af804f0f0e0a949bf8031080e0e4c3e080571c5201dc08c827a809f0014214806f047e092434c835f0f82020c027926d2d86035412e83432ada421c07284bf050d0396391831d0781013e002808300de1f04214823f0d320dc41ee8397009e114c04f80e51e4e378c1dc8f7501f65bb4a2d855b06ee50d207dcf751e4e3dcc7f8943514b24694b4b90bc809f5324ab6804f210d03961af80bf08a6027cb8d928f1bc6033c2ee4083800a) (q (ReplayFast.packedGroup 6 0xeac3019169018607a402a801f069507a60ce82d103565e5409040c38332072c0619205024206aa038c5850b660a1a023c2d90b0a547c29e85b30cf216a40388c8d008d01c60f49398808f199c16c85850b6614f433c85a92a3e09b49d195f700e20e7c14c804702d206442d982d92a3e1e0c0b1831d0207176c07740718b0a16cc29e86790b5206c416c951f04da4e8cafb830906960b2416b82a31d565afc03881632522040c07742a585b2479c2c2423f82c600640ce823f03950a060318237039e248c12e426b8cca09ac08d41af916a246488781ae83530b64879415984c2058c0ac90bc82971d9c193414382d202fc15b83c30ce505061308c5482374a841d441038296011a05bc0a52d11007e21182a52d6a08bcb6a81b5054a108c11791632dae046c1d88371056a0f8400f806f005e105443287e710c61fec1d381632daa36ac0a082d7016e040cb3982b2828300bc0a1800d028238c44c58e36816f3ae405b8280823708bcb6a96d72f42108c0cb81b1090d007e11796d72daa065cbd08423003e121c0d482610601007e211822f054a0b54b6a81972f42458c05f836f0f0e12dc00f970f036a046c0d68076874f08bcbd084dd031508be15284232d6a08bc1d3834107be0f443ab8423054a0d9ca7d9315086605dc9d98bb70d1a44621e8c3a707be1d5c1a0822f08460d9c98a8177054a53ec219810b07a209721efc0d906820e9c1178bc1180a46ec5ea43dd97822f9cb958c0487a3132426743a7837219641d392db122647641b393152d9205dc9338c08874f08bc5e240ef80323b52075c0eb01de3912120c7390e7e0902018c41f0061077e85e81df1de107660ec8ebc85070a0c101415b87a604ba033c767089a0abc03341058d8a056a06bc71506ae1c346a8406785421e141a182e1074e0b541e5829928d226e406b806707a10016082800486631b2419841bf8d9206fa007c6c9001d03e607c800481cf039c00240078d92001a013c02700090c061808004809f013c002405180a20012172c2e500090f6e36680048237046c00242518d920942018c031000901f603e80048043008400243398672001203bc077000902a6054800487a35a9c00242298d9208a2113c227000900960128004879f109400243cd8e2e0012146c28d00090f2e412800487934d3400243c789e600121e0d27f00090ef68108004877759b400243b3a0ca00120a3c14700090eae7d58004875338a400243a7a44e00121d0c72b00090e7e69e8004873b2ad4002439b8d923caa1cccb7100090e5e2fc8004872b1b245284393aada00121c8d51900090e2ebf7800486eb5cfc002435d8ade00121a9d81500090d1ec0b8004868b14b400243438a46001219bc91100090cd6255800484ff1b2413f432ba4520012193d1e9000901be364806e864b0d1400243158dd20012181c6e500090b8635f800485b31af400242d58d320012162c69700090b06349800485671b241a942af86860012154c52500090a9e37d800485331be400242958dea0012064c6fd0009026e12482950192180455a97db2fb2331c5608b1501362c5a064c29504c20324082818f039a110430696f723be30d4157927f060603e40e481c703865a74ad0913505b2126c6638eed1cf6032c8034105adae0e5418082230605032614c843304920a5459080c90e7224943e7939b161e041456092f7222a102c0188b068533143412492212f822c945838b2115822c643a284130eae1a3c4d482491cfe2ca214ac2952f820cc4592800504922c1c0c78295220e2b0488a891321f2276c61a8b14852b0cc40028433019224943e782490d02531458942758386094a12ac1cf10da2f1a0f1d801039d015e982805683bb1cf4c6441d781de0b820b0c2a902c1075600c81e2803f107400f414d817e05320d2c53f058906860ee84e280ab015419b4185839a0cd20b0c0292ea900160028be482471f549f7411d881e0dd2050c7390a761d6c2e394512e3e15642e485c5094e0584684409d86921de408e88f912260d8a022c75b11522304482939d0b925dd409c81d5042a075c1e98f551db60f2c050859f0245001613a8163013a300c00281a50e860114616953117e9011629c8005008a06943a18c2d06aa4bcc610892501565fac58f4005800a06145fa4005813a300c5e9844f071e0014610418580de3c3204ec1a5181e1d0c5e993430b562efa041c5370ebe0d1c3a183491156155c086936526b2171407892c1013a22f2022c275034a1d0c022840b02c62e240418c2d030a300c24b85b517a62fd49998254830b06940418c2d171209d40b187432a6230d45fa4083834a2e2413a81630c022f4c6018a490d1e5f6456f404584ea058c14a8083034209d40d2874305321804584878f12362244443860117361ae42db8591034a303c3bc81850b56204c5bc8529008a1f9c3469293098e13a46fe91c71b35020e0d0817704ea020c01782a71712507c0b18423037d0a9e0d08177171206943a1878f122643e4041802f283e09d40b182d50b6a4754a8784d31f9a0e2a0d0c1a50e860a5415982a70582020c3c7802f122643e45c481a11f8216748cd82d585aa0c5435b919917e90c5659a92c116590b56211822885830a9c14a86010b6e06442d58529008a3eca159c27502c60a540d287430f1e244c87c8b890532) (ReplayFast.packedGroup 6 0x98414980df01de058c06780e706ce066ca6b8253000e03dc01f800f004103de86a916900f1001e2f0973b001a0f04003827e81df065c15894d681cf062c072c06d01be033c2d5826102c601ecb9e98eb23f2170498e911b069645a4778828901cd01ee130800d0b823bc403d80e5125e426203dcdbf208601ecaaa821c81cf3f247a640e582c6170411e897c81bf477c14940d19686456c12e40cf8526477c03680cf05264c1413094d7031a003c07c40cface60a4a036c29323be0a4ca1280df01a20a4c0cb8193019e554c019876706620b643dd800300da16f203dcb070492104c560406d8a7e554c3b3833105b21eec001836700da01ec2b983290315037ea0b829281a30a4c0c980cf06620b643b387bb2b86251a067c443052502e673d82bf208102de198846f003e003e00780078452289c0034081841e1612015c59d0b0a1ca49cc807f0b56331c2c280810b3a1ca40b198ed2bee167c05b850f176602e401585ab00fe143c286825d05c21d0c5e08b33129a249430987cf298a19f4061c261052902e62d58cc7016e143c03f8bc48057036c01590d4816f01fc5ec85851b8e073c2ce85ab0e52058c05b8c3918ce4cbc48990f927de480459790f518fd02de2c298ed039e01fc66385ab0102167439481630b3e1ce43ab93590692172446780b70d1a4464219802b235d02de5028a071b2502061cd85190a2a20ac513817e80ff16ac827800280f71db40d2928e80e330d40b1406788a6015e17082af03e60caa029c2af05420f2c113841900a6461417285ed09da0dac0a78126805f019c02a8057005e331c038807b3002145409986b1026901ee09681e1048a01ec04b8a0e80fb1454355889111be14149a7988a80e31b0402b858500de6084c11406782160156017873900aa2f2c017805700ce1ce43408cc700f64abc5cf89191226247445088cf23b21f440388d010a72153403e8a1d18de277c2e285c921fa147c28e865300fe2cac0be815d117a4e9420783330c5a430203fca1d02c61e0c2289493029a184c5af8b0b03461dd203ecd01255e24743e8891323b2246445585c70eb656049ce92170c5a18acb2785c480e34abc48e87d11226476448c88ab142e31842e3875b0a7656042ab862d0c561714b2785c880cf011c663405780ce015c0178cc700e201ec6639801026d01ee663807103c604b2038c17b0d021ce496789df178d019e0b180598b720a1a02bc10b179600bc5ee873d00ab2454663402f805e3012023c681070a1454c47402f81b22f543408a4917cd00b635385d102f61a0c264851924ce22dc44388df1a4a5e64bd1982d0da20a7414f861f2a1100ae130806f0005009e32c878e803709ec1494015881e0752001c0030b3e000c2db8015004e1ec400d82c72f3d006e00a8003004e1ec4278801a804f0cdc00a4021ad9263ac1e0830e802b000c2db81630b66011c3c180270f561ec400a801b28d23d540c296c30396019c1a8819c802b009c00187b1002a16dc0b180470f065974016825728d208b407b962d253a16ac1a18225005600a4051808502d601f4010847905820c54126905f003206740af8f6b1ec23c847d28cfd210900b600185b72cba009c3d887ab0b6600540b1804705b21e0c74a863b02ca054c351952d017e048403d80fd005a00641c5826905da019c191813f1c56398c7d2909f1b2e3b4a013c02700aa070c01783fd0031015600185b702c616cc023801b235a6102013c59b0005005616c8015303e0ebc4878767000616dc02a801b004e036a02ac0030b6e0b640b88f7328b64504b2e80e7010219841e4819f0c21005600185b7002a006c8a080278b36198200ac0030f6216dc0b185b3008e20dc0c280030f6201542db88370b5602e43b385b3008e0b643c18067283e058402b8015253a00ac010807d31660b0418a8321065e0ed455e8131004d015e16c832501a21984ad08543049d01562db85b301464dac18b8015019e1982013c16d047d006e00185b700361ec40b1804713d1006e00185b702c6011c8e4400380aa000c01381630036011c13c401b808e0154013974d00b2575c0a582d9000643cc2d58163057a1e0c00d80db2396015c06e8821010201fc06f81fd0052022c0cc82c105aa0c0c9118479049a5fc41348fb91f0a09f47bc80fb023e00dc03895f51f0101c608f80711bc2071c19f81b312b604ec5938afa80e300dc10d8fc680b3015c4ae402785b260a200dc0b72d12028c1d0400380aa09d40e181a90866085402a82bd198e011c16c80030e3e1c9c29e85a1004e06f402c8019047201d427c83d3075e113cba68163058601c43ad9411003651d2038cbf316fe04bc482806307de2b5202cc0472159000e02a82bd008e1e0c2d484d90ece000c00c90ac80ab0b6487980470336168c3c181b1036e09ec00c80e4808f0a942c295f70eca16cc023963902d205cc02a98ff03223ffc10640558b66058c02a9859253a180a02ac1b702c60c0c29e85b305b2547c3b280550042016408183192bc901560b182bb253a066c077404780aa16943c185850eca0b64a8f85b3008e01c402a80c32732058c29e93a32bee00840cd81b105820b5409081871d560064ba681ab1199030e2c285a519190156038939902c60b6402383450b0a14f42d9951f274657dc3c1892130b262a4332929d1f3a)))) (q (q (ReplayFast.packedGroup 6 0x2e0459e8b7f04820c4c29d875b0622009c1b1890d11ce0dcc3b9403b8016000c221844f089a00c4663876705b21e0c05f8725007e14d40b1843306ee011c025803b02162b5c5f68bdd12a61d6c47a83ef20724de2023c21317022b2c5bf8ba30626467a01fc725017e002c16a8429009e175c41780b308360f4ca0e923507b64e248c9803f0076084c46e8b7c807f042c6008bff19862f7201dc58502c605ec2de8fb88063058c06c8c0516422e2c5fb830d0a762b8401888550816005444e891306be4db45f38c1b0e865a92017c1c31ca500868658e7d09c24392009c09b1611002e00985ab001600ec01096f3037d0086005833108de004c2d5803f0076002c198802f0042302456b8b4b04a2445448990f904b2123201fc02f00160cc400985ab083e00ecb39846f04a100ee00f800b802616ac01f802f18121aa401d80210d023014005840f2ce1002e0178c050042002c48d92ae801700bc01f8b4b06be302460280210d5200ec34088df0016254cb38400b805e301400980210d0202242148bff31ca27442fb800b104500fe01f802100aa00ea01fc5ab002500ee00983d7005f331c010802f066200fa017c03b005e2dea01dc047004100be010859100aa008401f8bcd00b60082016c02d29c5004e0c5802f00262f640178bc7005e00845e68681298a01fc965402f8026003cb228785005e331c2c38020805f131c35580210d021de45ef8beb06622df4017834d1df21c0c3a0865911d646fc11d8be105362c4c0828ad2805f2df401086810c2600ec48d88df005e479201dd2db06f21e4432c8be1277601d2017c27d0a22131c0108681110e13a4017806f1c0500be26386ab0d021de4bcc89a701260b7a009c00f00421a043bc87a10d5211bc00984c70a225914701802f17be0b3c14b888711be269c01d84e923ca227c04882b930ed00be28884c700421aa43408743265e246c44388df134e13a48f282b905fa331a009cbc7005e0084007932f122643e448d88df0d521a042ed904f168a1b443098013162221f49f7807116f5004ea0b8b7b2926004c3448162805f008449a8bc88043017419887a1004216ac02e8331005e084a02ec13701b204440dc81cf03c6284408585ab001d010e12b81de807f1a042c8803f00860d3a01fc2fb0d02016c12a8bc717b2246c3a181a70a720d5446f843317a2098c05b8b11086e00fa02dc681237229245f5404380863c242c38bea80872f1cc748bd8807f2c240438b7a806305ec1798042805b074c9c2402183720444109805b00fe00fc3b38021001e0174b22803105da073c263802d118a4432018c1630d06073c018824880bb01fc0b18585001e1a0c22682492c8a073c6fc824680b7003c010811100b6042a01fc111001e0084148803f0b6e042c007802100b7016c031403f889e43ccba686a5039e529c01f8585072900fe2638683046608ac10882350efe0a742e8848b0d66532c87f889311d6235c28391e505ee1812016c891001e1a0c12481cf05021b1403e4021805a1134b22803f0b6614f40cc807f0042058c06e81cf0f1a092201fc02d001e1a0c0108163089a05e2016c02102c61d9400786830522591410981cf022200c426382490d8a6144085920d005a22dc02e8236806310d46ed82468043113cc05866d0e52062a007c25d00422ee45a18745001e24545d8400f9762003c0018bb717720b640108b430062058c5e0803f003e2de416d8359023a01ac5da9219301610ccbea9873161d00fe5db802116861d14007803102c62b3c4a48ef30dfe2c3cbea8bb4804300c40b1800f00422ed4552818a80430084007803f1772000c5db8bc10b8e184c188891d26da467c5dd93bb159d003e0078bc4806300c401fcbb31762161c5dc4031801e2f140188b7900062edc1868acf007e2c3c96c885505b6244c1fe936d07462eea01fcbc1001e2f140018bb700622de43c1830d159e0d0c262920d11722474157830726da102c16d927b177500c60078031178a020c635822f007e244c8ec8bb1013b0d6c31340318062020e0078bc5176e0cc40014031961e003c0188bc5159e108cbfd40319de62ec2010c7391781003e12e802102c600c40078949161e4fbc49287cf298a2eca007c00f00625aac1558083122643e44a14031801e108cb39800f00420d040b1825d160605dc5db8123161d001601880048107097401fc659007d00860078441004100fe12e80d125ee2b3a010c25d001e063c88393d501a25bcc04d86b71686252461a87450dae2ed2007cb79001e10e40b1843704ba2f045878739007e020c1e98021176a54c4b8f8bb712061e1487c81e71285008601f8b79001e2f042ed8bb1176e00841f3870a8107097439c8b79086e2c3c21c816306be04245da9531176e1e140f38bbd0d5e0da45dd97b91292639c567403f85b62ecc5bc800f0872058c21b825d16862c3c1ac803f176a02ac3448020807f1d0c3af85370139008612e8bb70ad22ec2007c021001e2ed42ed818a804309745bc82cb16aa09745bc941b124a1f3c42c82db1a1d003e007875f04ba1e9c493892b114222ac3e88bb30e8614dc2ac8cc7126a17149c089e305d22f02007cbb904ba2de4165976b12561f4449287cf124e22ac450875f17661d0cc7e939d0b8a44c49c19439010604ec09e851309122002003c0e500da) (q (ReplayFast.packedGroup 6 0x1a8c53082a6800b0004016816304c2002c229801f000a63ac03d83a905c61a8c1fd81da805b0004130802d08a6007c00298eb00f60352016c00100160b141308e1702c60e5c146801b0d46076a013c00104c2170470b800b286e58b405182e1014a062c162836c804b000413085c11f82385c0b1800b0282402c0e88ef128d23f0c08d818b058a0c74875896509f9006e00582e1058a3efc77a80a70066049408b81b70002002c17183530035008e000816304c2056447e80431f8100161af800b083e5aac00f800500ee2804b2e98eb078e00ba010c00f21d65fb4010401d800247da00ac367277d00463c282e10e4a150c15687850582090c1b640038002098476f400180160b6400080110ece000c06c8137039e4a1c1c788b528aa08da000c011026e000400880d880030044001800100160b64c0680628007004401d40018022018c0e78001003e004400582130ece058c00a82d90f06000c124844d02c2014cbf1800e800705ec9ef88bb243222d446788a10e7a10d41f99225067a102c06b81948003004409b800b05b20004008980d0ece000c08581cf00c60364943838f116a0e4411b40018ece002c00a80110006058c085813704be1df429c80010886036439e801d0aa6008c0ca81cf250e132cbf186cf116e22d4007805104924f4499f837b0ba21d649ba401d80160f3c00185bc8003058c00a80110016000c08581370ece0b64109817b14ee4f7c0ca88b5117646cc45088cf24320364000858500c6009c02290f28003002c06c873d0426000c08580010492428487d840b01ad000606c8783089a5d340a6800102b608da00ac1110023331c0058011004a007400a801117ce002c001801f006208c4602401d802a00440058003003e1ce400e802d073a5f6c9a1800f058a00c4a1481af1226247445091d90fa24a1c2e2850d23be5bdc33c8c8308ce28f45f6402d8016004400f8025005a00c6205806c805b00440058003003e007400a81630e724d0c0078025058a50a411881af1236247456b8b4b139e274c4508847119e1f4422183cf06ce01442e485c50b7a2c5c17882150432085c2868513018e00b41e983d51cca1ffc8b3856522d2555442881d901ea3a02016c00b05b2000c6ee8775025e26ac384870d0c263004233956f16ca0a641ba826517fe1314907401d8016000c008801517ba1ce400f8ad3233e3bcc4898b1323b2027200acbc717aa004400587390006007c221836717962b449c392f30d1e467c00788c113be246416285c502ee22842869425081219e49c381dd1946003a008c01117aa00440058003179600445e38011002a2dec00e8163061a05ec9c38ad113be003c0448687179d00764db89bb00161ce416c81cd301a2f243ad809725ae485c9798d93311d00560088bd500222dec00e801100160b6401f801502c650a448c891d108e22ac46787d1301a00fc5a2838901422f2200ec0110016000c5e540118016000c16c87830022154c3b2801d0e7200c40b1804f00aa4d0c0078059002a2d2ca148c3d1226247458b912d0fa211340b085c900a600b456b40598016000c5c0405582c61ce4005803f16fa292c9c392f304621b3c5828b3d001e2414205829306fa0d4c0978b0906f64f42027c1630e72154c02784cb00aa016400792db2742033202cc0bf0e72002c162834700b24a1c29c8a4b14924bcc36788b504ce1a3c48284671142392c1cc875915b901660b1807500d501560b18055001e016402d805d00d70c1c5be405d80ea2df44e189bf011220545f0405b8e721de4943853914964bcc11893d10d9e22d4482840b06f6228406b93ec80b32c24183841115822c4c0448a4b163501569c38cff1625013e00582d900061e0c3b280bf02c61ce49a1800f058a175c5c087390016000c5ee9343001e0dc41fe804f28524db44a9808917fd013e29a800b00061ce44e989cf12362464489891d1076228489687d10a9a17242e282150432085c289804f162e1134ba6855d0ada3d52027c435053a62ec2f8830502560cb49c5403180b2004200ec01100160b64c06800b000630145f3800b0006058c5c584cb241a22e448e817b061a00745aa8ae126da0f740448c1a802300c45c5803117ee013c5f38055039a1d0cc6188b5114214ec2a58b051172247445b889109964b5437f910f26da44a48e88645081e16546318513117a206c008933480ab002c0018c04809f002c00180310b7a058c0058003009e2d54602801d17cd013e0b18bf70016161400182d90f0602fc602830d02f60e3c5708fb91846062c16a87630cd100c60058003009e015439c800b00061de40e69343001e0b1401884cb257654ac2c9805d0c8e1a1c34788b506ae5ac402d4031817e0dc45ee8bed0c522ffc0448835006206ba02ec739254654ac45a88b923b21a1c34788a11156233c48e88bf0f1e102c02d80a1059a26fa02dcbf101122b5202ac5bd00160b6401390f2809f002c001804f00aa0054a1481af122622ac8ec98c317ba0f3418d8c0080ab013c02a80152852244c8ec92bb25450156005800317d9013e005800317020b9c5bf404b817a092a023c6630cd60a5201dc00b0006042a018c9530215009e2278163089a110c0058003086600c4663803b004e011c08592d31695011e01f8063032a0e34124403f802a0c1a013c2770426) (ReplayFast.packedGroup 6 0x240c584dd000e04e413092490b76154c64481cd1e3e423c4838805248e006c042801d212258dc72f80172cb63e8c0ff8ed0803b073407881ba8037241c4048871100a21bc01c98370b1e58e42a4908d0942426c84884571fee1fac30d8470801f002c02380c90e4a35ba003c001000a0984003800f03f606c477e400f8002001c130800f1dfa0714000800704c2003c77e800500163e0c009c2dd085603cc004818b00230ecc19c400f800200440078261000a000c10282070026006c0e38f36803700041308005040a000c75c82070026072c04c81510b761e142cd85dd22d20dc439283c521763ef484b901720b500460008261000a000c10282070026401a007c00104c200140018205040e004c0e28f36800f0004001800504c2001c0078011040a081c0098eec8033005c806401180020984002801100123e0a008c00104c200140038e9904123dd40078f47021e000c7ad81cd002256ac0e496f305c60f9c5c78b8117162dec1ec92950d6a132c448859503c900460008261000a001c09480031eb649240078f47039a004471b4017811e043c92387f9101e573c98c8181056a0dc41f08068802303a48b2881b248e59340c5400f83f607fc74c4007800204a40018005039a09846638007040207ec7ad8f752492038c0da8e37011a0be400691650196594c40c881b1efe0bfc3f69247020e0a0c7af40078002001c17180110392003a009c0010025003e00080c5000600140078013a02600242dd400f8002000c13090070002000c00280c5041609847de800104c203140018eb91cf60004087809502ba00140e68261002616442d5946b2482060c00782b506e2204c40790bb00d21fcc40d82f92de64c9c62f800d20b654048704013800200140a885ba8023000400382e300060014130800b040e3d6c7a381c91c6e3e0c00080e3040e073400485bb1912154c7bd80131efe12f400840138a0212943fa946d002e3ddc26e8064802304a49248049007235140c593a3263657dc27784f5028e3da47bb800d09460c2a004c5b50b09001e0008003000a07341308007040e3d6c7a380e323863da400082611eb600140e6910506e25f447c14007800204a4001840b0396031400281cd04c2082c0088f951f5a038c0ae8c631036207c3fc8843000e3e8c1be899b04b6075c0048f97001a594c17680fe800f000400280030416098400583b5000e3e6400682f504de0cea008c001081603140948003000a0734130809500223fc4071815d2386422c1da800705ea594a008c001021e025420580c50252000c00281cd04c20f9c0c08811101e1fec40d8a3500223f9c0718c62802300040028261076a001c18f82f50025001e0008167000a002c8fc828f02a20eb41dc83a50b7603fc16987850b3600440c34003800200140e68261044607dc0fa81eb03e2070c0de81c105c6000c7ba8e991dfa3d1c71b809507ce043c0708fbb1b5a003440888130ff61fcc3f38a35015e080c7b4828b0161000e00081c305c607040de800503d607d40fb8223039a09840018e851e4e3bfc71883e7022603847dd8dad001a204440988070fe61f9c0d0932704063c7c1428f12800700040e182e3038200140f881eb03ea07dc1308019000e000a00cc00102ae070c17181c1000a07ac0fa81f70442073413080190b2216d42c290bb1f7a39ec90f81891f76490484b800d06e247e200cc00103860b8c0e080050442073413085bb0aa61864483837106fa0e04402924703161374b2d80159ca23c0472f40079d4e3a647768fa9103a01044088ed1100e0682002c001000a00542e185db000a00542ce80010032001c00a85c302c6098400d90d50aca27a200dc001003200142d58007002a058c130801b003a00ac6869068803b000400d8261000e0064c20816280370004130801b058e00747e1800d28d2001400f85ab000e00542e18785001615941c385730aea01e41fc84cd02420b041ae80a901ba032473d83b1077e00a404592ed0bd600dc24d8f6d009a09cc05c8118803b006c00c979e8037000400c8007002a00143c2816304c2002c034801b04d60d0c229809f01b6018408a90ba803700040b1800b21aa019c0694019803a0052003c005038600041718019003e505c0034015800200549cc8020802b0004002878502c60984005801512fa446c00d819b0b46114c02b81ab017e01a200dc00104c2058c00a911b003605a4875401b80020014130931d0b56058c00a911b0016006c2d486650cda43ac012c0012c7262a406140238002008613090ea80371e1438f87270a7a19ca00ac001000a1e140b182610016006c7e1811b002a05042d4871f0e4e14f401a90ea8037058c47e8015a63a4b9a002c00102c6098400585c1000a006c010802306ca4ba43cf81f907820052010c001003651a400282610b82385c0058fc3004a046c982879f051a0b1416080208037000400282610b82385c0b1897d004a062c01383fb0036114a013c00104c21704002816312fa402cc6b83b12132385c171802721d6050c26f95591e722e74925402780020b8c0c5800504c2058c2e0897d004a402cc6b83b11de242640b1800b036213bc79c837d24da3d341cb81d4800b00042e08005035a008a002c00104c217040138e1702c6002c0c582c5005a19b4002802f03b6014400d402f8016))) (q (ReplayFast.packedGroup 4 0x43aa001c001000a09840058009038a004c73d80010012071c171800b04c200140e280130362001c001800d0aa6401c7de80e9002e023c01e90ba801b06c40e690071c5a3ef2004c0010012001c0028261001a003c2da818b09ba154c0e68f370c32241c1b88805248e30d403482b501824f9c73d400f8002003400480070272000c0028261001616ec3c281910b561674007840b03963ef400b81011bca0d0ca2c401780020984104805f1dd9003e00085bb000a06440068009039a098417181c91f7a3cdc00c8e7a801b0004004800304c2401a004c001000e04e40018005039a09840048c890b76154c2b1855d001a3c1c0868619120e0dc4402818b27465f4492387f909ba3f9c4cd801706fe0b8c7228fcb036e012c7ca82b5016900360008005001216ec2ae85630aa6322400381cd04c2062c007800d002e0e0c7074017818202ec0e484fb1a460edc039400d8002098400280090b76158c2ae93a3001e005c0c584dd000e04e492485531912000c0e684f709de13d42328f29003655a400680eb037638848da401b827249242a981cd00160eec00d8c35028a01a4405880510120ad41c98271108a491c91d82ef001a082410083351d723f8c10f8e1a803704e4924855306e2186471880e91fd1003e3bb81750a92003a00bc001000a) (q (ReplayFast.packedGroup 3 0x40038003000a09840068c490002098487280ed015a073400585530046003c0aa8221029205bc8058f8703763ce2007d639306e0042006c001000e000c002826100160aa4875800104c207342c282dd05d6163c2a98f39201605540a480e903763e1a004c191233619b433285ab0f0a57dc1de8025044205241b04007800e154c000800304c23122003c001000e000c0028261001207048054009800207341308e450442070c0d681bd05c638ec71880091c6e18641b8837d07020052004c10f039a07bc0f68e6d1f520f9c0c088110ff6266c72f80411cf5001e000800304c239f40018005000209840da82150102) (ReplayFast.packedGroup 0 0x40038003000a0984005818b001a00242c2400d8002098400190ea800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37576 : (runProg 6 (evenMask 217) (s37576,get4 s37576 0) p37576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h44 h47 h64 h78 h91 h96 h103 h106 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37576 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7477,(R u1 Z8 1)⟩,⟨Z747,(R (R Z4466 u32 32) u96 96),Z747,Z747⟩,⟨Z1495,(R (R Z5627 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2634,Z6666,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z170 68),Z3671,(R (R Z7686 u47 47) u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),Z4967,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),(R Z5745 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2755 53),(R Z6896 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1151,(R Z5174 u112 112),Z1151,Z1151⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4258,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1305,(R (R Z5513 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2240,Z6377,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7284 u44 44) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,Z7512,(R u65 Z25 65)⟩,⟨(R u78 Z785 78),(R Z4522 u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1533,(R (R Z5643 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2674,Z6725,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z212 65),Z3710,Z7739,(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R Z4991 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,(R (R Z5783 u106 106) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2788 117),Z6924,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1177,Z1177⟩,⟨Z2053,Z6130,Z2053,Z2053⟩,⟨(R u121 Z2934 121),(R Z7132 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z641,Z4374,Z641,Z641⟩,⟨Z1337,(R (R Z5544 u106 106) u112 112),Z1337,Z1337⟩,⟨(R u110 Z2326 110),(R Z6448 u64 64),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3211,(R Z7348 u44 44),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,(R (R Z7560 u44 44) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z897,Z4598,Z897,Z897⟩,⟨(R u91 Z1591 91),(R Z5664 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2717 u124 124),Z6787,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3759,(R Z7798 u44 44),(R u78 Z274 78)⟩,⟨Z1090,(R (R Z5060 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R Z5845 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),Z6965,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R Z4084 u106 106),Z515,Z515⟩,⟨Z1211,Z5338,Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R Z6214 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),Z7180,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1385 91),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6510,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7396 u47 47) u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z7641,(R u4 Z153 4)⟩,⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1700 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z6839,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3801,(R (R Z7836 u44 44) u64 64),(R u4 Z335 4)⟩,⟨Z1123,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1123,Z1123⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨Z2894,(R Z7017 u44 44),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z563 4),Z4174,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),(R Z5371 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6306,Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R Z7233 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z722,(R (R Z4446 u32 32) u96 96),Z722,Z722⟩,⟨Z1447,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1447,Z1447⟩,⟨Z2572,(R Z6592 u47 47),Z2572,Z2572⟩,⟨Z3372,(R Z7439 u44 44),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R Z7486 u47 47),(R u1 Z12 1)⟩,⟨Z751,(R Z4476 u106 106),Z751,Z751⟩,⟨Z1499,(R (R Z5631 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2660,(R Z6672 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3677,(R Z7696 u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R (R Z4979 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1776,(R (R Z5750 u103 103) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2759 53),Z6902,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨Z1157,(R (R Z5222 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2001 u47 47),(R Z6081 u44 44),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),Z7083,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4264 u32 32) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1313,(R (R Z5517 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6390 u47 47),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3158,(R Z7292 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7521 u64 64),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4536 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2681,Z6732,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z3718,Z7757,(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R (R Z5002 u103 103) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),(R Z5800 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1181,(R (R Z5258 u103 103) u106 106),Z1181,Z1181⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6150 u44 44),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),(R Z7151 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4386,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1368 91),Z5564,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2347,Z6469,Z2347,Z2347⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7365 u44 44),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,Z7576,(R u4 (R u1 Z89 1) 4)⟩,⟨Z908,Z4626,Z908,Z908⟩,⟨Z1595,(R Z5684 u124 124),Z1595,Z1595⟩,⟨(R u53 Z2723 53),Z6798,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z302,Z3763,(R (R Z7811 u44 44) u64 64),Z302⟩,⟨Z1103,Z5080,Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5864,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,(R Z6979 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z526,Z4100,Z526,Z526⟩,⟨Z1224,(R (R Z5343 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2145,Z6238,Z2145,Z2145⟩,⟨(R u57 Z2955 57),Z7188,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4434 u32 32) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u91 Z1389 91),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6538,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3319,(R Z7408 u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3606,(R Z7649 u47 47),(R u4 Z157 4)⟩,⟨Z966,Z4703,Z966,Z966⟩,⟨Z1720,(R (R Z5715 u103 103) u106 106),Z1720,Z1720⟩,⟨(R u117 Z2742 117),Z6850,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R (R Z7846 u44 44) u47 47),(R u4 Z345 4)⟩,⟨Z1127,(R Z5131 u112 112),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R Z6018 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2900,(R Z7026 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4202 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5381 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2225,Z6322,Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R Z7247 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z734,(R (R Z4450 u32 32) u96 96),Z734,Z734⟩,⟨Z1453,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1453,Z1453⟩,⟨Z2585,(R Z6610 u44 44),Z2585,Z2585⟩,⟨Z3378,(R Z7450 u47 47),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R Z7500 u64 64),(R u1 Z16 1)⟩,⟨Z755,Z4506,Z755,Z755⟩,⟨Z1509,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1509,Z1509⟩,⟨Z2665,(R (R Z6686 u44 44) u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z181 1),Z3684,(R Z7722 u64 64),(R u1 Z181 1)⟩,⟨(R u68 Z1015 68),(R (R Z4983 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,(R Z5759 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2763 53),Z6909,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3868,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1163,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1163,Z1163⟩,⟨Z2033,(R Z6098 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7094 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4282,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1322,(R Z5521 u103 103),Z1322,Z1322⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7302 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R Z7530 u64 64),(R u65 Z33 65)⟩,⟨Z859,(R Z4556 u106 106),Z859,Z859⟩,⟨(R Z1548 u96 96),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2693,(R Z6747 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R Z250 u14 14),Z3733,(R (R Z7767 u47 47) u64 64),(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),(R Z5008 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R Z5825 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z6938,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3950,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1186,(R Z5268 u106 106),Z1186,Z1186⟩,⟨(R (R Z2081 u103 103) u112 112),Z6170,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),(R Z7162 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4422 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1373 91),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6486,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3247,(R Z7383 u44 44),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R Z7596 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z915,Z4642,Z915,Z915⟩,⟨Z1599,Z5694,Z1599,Z1599⟩,⟨(R u53 Z2727 53),(R Z6805 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z310,Z3780,(R Z7822 u64 64),Z310⟩,⟨Z1113,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1113,Z1113⟩,⟨(R u117 Z1903 117),Z5966,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),(R Z6991 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),Z4116,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1232 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6270,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),Z7193,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,(R (R Z4438 u32 32) u96 96),Z707,Z707⟩,⟨(R u91 Z1393 91),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6558 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z7415,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R Z7659 u64 64),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R (R Z5722 u103 103) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2747 117),(R Z6868 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3829,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1131,(R Z5140 u103 103),Z1131,Z1131⟩,⟨(R u110 Z1955 110),Z6034,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2904,(R (R Z7035 u47 47) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z589 68),Z4223,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1288,(R Z5405 u124 124),Z1288,Z1288⟩,⟨Z2232,Z6342,Z2232,Z2232⟩,⟨(R Z3074 u64 64),(R Z7260 u44 44),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z738,(R (R Z4455 u32 32) u96 96),Z738,Z738⟩,⟨Z1470,(R (R Z5619 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2606,(R Z6634 u44 44),Z2606,Z2606⟩,⟨Z3385,(R Z7460 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R Z7507 u44 44),(R u65 Z21 65)⟩,⟨Z767,(R (R Z4516 u103 103) u106 106),Z767,Z767⟩,⟨(R Z1525 u14 14),(R (R Z5639 u32 32) u96 96),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2669,(R Z6710 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3692,(R (R Z7731 u47 47) u64 64),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R (R Z4987 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1814 u103 103),(R Z5779 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2783 117),(R Z6916 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1169,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1169,Z1169⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R Z7117 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4302 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1329,(R (R Z5535 u103 103) u112 112),Z1329,Z1329⟩,⟨(R Z2320 u46 46),Z6426,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u110 Z3198 110),(R Z7331 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3538,(R Z7551 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,(R Z4572 u106 106),Z887,Z887⟩,⟨Z1569,(R (R Z5660 u103 103) u124 124),Z1569,Z1569⟩,⟨(R Z2713 u124 124),(R Z6776 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3739,(R (R Z7788 u44 44) u47 47),(R u78 Z262 78)⟩,⟨Z1079,Z5021,Z1079,Z1079⟩,⟨(R u68 Z1859 68),Z5833,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z6945 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,(R (R Z4070 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1206 u32 32),(R Z5296 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z6194,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R (R Z7171 u47 47) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1377 91),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2446,(R Z6492 u64 64),Z2446,Z2446⟩,⟨Z3261,(R (R Z7389 u44 44) u47 47),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3591,(R (R Z7624 u44 44) u47 47),(R u4 Z143 4)⟩,⟨(R Z941 u27 27),Z4674,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),(R Z6826 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3787,(R (R Z7831 u47 47) u64 64),(R Z330 u103 103)⟩,⟨Z1117,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z5982,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2890,Z7003,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z551 4),Z4142,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),(R Z6292 u64 64),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3001 57),Z7200,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z713,(R (R (R Z4442 u32 32) u96 96) u112 112),Z713,Z713⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5607 u32 32) u96 96) u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6570,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,(R Z7675 u47 47),(R u68 Z166 68)⟩,⟨(R u4 Z986 4),Z4938,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5735 u103 103) u112 112) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R Z6876 u44 44),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1137,(R Z5156 u106 106),Z1137,Z1137⟩,⟨(R u110 Z1967 110),Z6050,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2908,(R Z7048 u44 44),Z2908,Z2908⟩⟩,⟨⟨Z611,Z4236,Z611,Z611⟩,⟨Z1296,(R (R Z5509 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2236,Z6358,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7273 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z742,(R (R Z4461 u32 32) u96 96),Z742,Z742⟩,⟨Z1474,(R (R Z5623 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2610,(R Z6653 u44 44),Z2610,Z2610⟩,⟨Z3413,(R Z7471 u47 47),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R Z7478 u64 64),(R u1 Z9 1)⟩,⟨Z748,(R (R Z4468 u32 32) u96 96),Z748,Z748⟩,⟨Z1496,(R (R Z5628 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2635,(R Z6669 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z171 68),Z3672,(R Z7687 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R Z4969 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R Z5746 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2756 53),(R Z6898 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1152,Z5183,Z1152,Z1152⟩,⟨Z1990,Z6074,Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R Z7077 u44 44),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4261 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1308,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1308,Z1308⟩,⟨Z2241,Z6378,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7286 u44 44) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7517 u44 44),(R u65 Z26 65)⟩,⟨(R u78 Z786 78),(R Z4524 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2675,(R Z6726 u44 44),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3712,(R Z7740 u64 64),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),Z4997,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),(R Z5785 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2789 117),(R Z6927 u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1178,(R (R Z5245 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2056,Z6138,Z2056,Z2056⟩,⟨(R u121 Z2935 121),(R Z7134 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,Z4375,Z644,Z644⟩,⟨Z1338,(R (R Z5548 u106 106) u124 124),Z1338,Z1338⟩,⟨(R u110 Z2328 110),Z6450,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7352 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3548,(R (R Z7565 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z899,Z4602,Z899,Z899⟩,⟨(R u91 Z1592 91),(R (R Z5665 u106 106) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2718 u124 124),(R Z6790 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z277,Z3760,(R Z7807 u64 64),Z277⟩,⟨Z1093,(R (R Z5075 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1865,(R Z5846 u112 112),Z1865,Z1865⟩,⟨(R u117 Z2845 117),(R Z6966 u44 44),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4086,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1212,(R (R Z5340 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6226,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R Z7183 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1386 91),(R (R Z5596 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6514 u44 44),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7397 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3601,(R Z7642 u64 64),(R u4 Z154 4)⟩,⟨Z956,Z4688,Z956,Z956⟩,⟨(R u65 Z1703 65),(R (R Z5709 u103 103) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),(R Z6843 u44 44),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3803,(R Z7840 u47 47),(R u4 Z339 4)⟩,⟨Z1124,(R (R Z5125 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨Z2895,(R Z7021 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),(R Z4178 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1270 121),(R Z5372 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6310,Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z7235 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4447 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1448,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1448,Z1448⟩,⟨Z2576,(R Z6600 u64 64),Z2576,Z2576⟩,⟨Z3373,(R Z7441 u47 47),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R (R Z7487 u47 47) u64 64),(R u1 Z13 1)⟩,⟨Z752,Z4478,Z752,Z752⟩,⟨Z1500,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨Z2661,(R (R Z6678 u44 44) u47 47),Z2661,Z2661⟩⟩,⟨⟨Z175,Z3680,(R Z7704 u64 64),Z175⟩,⟨(R u68 Z1010 68),(R (R (R Z4980 u32 32) u96 96) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,(R Z5752 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2760 53),Z6904,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨Z1158,(R Z5224 u103 103),Z1158,Z1158⟩,⟨(R Z2003 u47 47),(R Z6082 u44 44),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),Z7087,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4266,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1315,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨(R (R Z2292 u106 106) u124 124),Z6394,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7297,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7522,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4542 u103 103) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R (R Z5648 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2683,Z6733,Z2683,Z2683⟩⟩,⟨⟨Z225,Z3719,(R Z7758 u64 64),Z225⟩,⟨(R u117 Z1064 117),(R Z5004 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3885,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1182,(R Z5259 u103 103),Z1182,Z1182⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6158 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z7153 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4406,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1369 91),(R Z5568 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6470,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3243,(R Z7367 u47 47),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,(R Z7577 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z911,Z4630,Z911,Z911⟩,⟨(R u91 Z1596 91),(R (R Z5690 u112 112) u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2724 53),Z6800,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z303,Z3775,(R (R Z7816 u47 47) u64 64),Z303⟩,⟨Z1104,(R (R Z5102 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z5954,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2865,(R Z6981 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z529 91),Z4102,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1229 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6246,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z2956 57),Z7189,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4435 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1390 91),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6546,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3321,(R Z7410 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R Z7651 u64 64),(R u4 Z158 4)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨Z1726,(R (R Z5718 u103 103) u112 112),Z1726,Z1726⟩,⟨(R u117 Z2743 117),(R Z6851 u44 44),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3826,(R (R (R Z7847 u44 44) u47 47) u64 64),(R u4 Z346 4)⟩,⟨Z1128,Z5134,Z1128,Z1128⟩,⟨(R Z1949 u46 46),Z6022,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2901,(R (R Z7028 u44 44) u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4204 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5402 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z6326,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7252 u44 44),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z735,(R (R Z4452 u32 32) u96 96),Z735,Z735⟩,⟨Z1459,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1459,Z1459⟩,⟨Z2600,(R Z6618 u47 47),Z2600,Z2600⟩,⟨Z3380,(R Z7452 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,Z7501,(R u1 Z17 1)⟩,⟨Z756,Z4507,Z756,Z756⟩,⟨Z1518,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨Z2666,(R Z6702 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),Z3686,(R (R Z7724 u44 44) u47 47),(R u1 Z182 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,(R (R Z5761 u106 106) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2780 117),Z6910,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1164,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨Z2035,Z6102,Z2035,Z2035⟩,⟨(R u57 Z2927 57),(R Z7106 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4291,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1325,(R Z5525 u112 112),Z1325,Z1325⟩,⟨(R (R Z2316 u46 46) u47 47),Z6418,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3183 u46 46),(R Z7304 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,Z7533,(R u65 Z34 65)⟩,⟨Z864,(R (R Z4562 u106 106) u112 112),Z864,Z864⟩,⟨Z1553,(R (R Z5652 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2698,Z6749,Z2698,Z2698⟩⟩,⟨⟨Z251,Z3735,(R Z7768 u64 64),Z251⟩,⟨Z1070,(R Z5010 u103 103),Z1070,Z1070⟩,⟨(R u68 Z1853 68),Z5826,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z6940,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z3963 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1189,(R (R Z5270 u106 106) u112 112),Z1189,Z1189⟩,⟨(R Z2082 u112 112),Z6174,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z7164 u44 44) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4423 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1374 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2439,(R Z6489 u64 64),Z2439,Z2439⟩,⟨Z3258,(R Z7385 u47 47),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R Z7604 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z916,Z4644,Z916,Z916⟩,⟨(R Z1603 u96 96),(R Z5695 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2728 53),Z6812,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z321,Z3782,(R (R Z7824 u44 44) u47 47),Z321⟩,⟨Z1114,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z5970,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2881 u64 64),(R Z6996 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,⟨(R Z1233 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,(R Z6274 u44 44),Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u124 124),Z7194,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z708,(R (R Z4439 u32 32) u96 96),Z708,Z708⟩,⟨Z1394,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6562,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,(R Z7420 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3639,(R Z7666 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),(R (R Z4908 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1741,(R Z5723 u103 103),Z1741,Z1741⟩,⟨(R u117 Z2748 117),(R Z6869 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1132,(R (R Z5141 u103 103) u112 112),Z1132,Z1132⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨Z2905,(R Z7036 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z590 68),Z4224,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1289,Z5408,Z1289,Z1289⟩,⟨Z2233,(R Z6346 u64 64),Z2233,Z2233⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7262 u47 47),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z739,(R (R Z4456 u32 32) u96 96),Z739,Z739⟩,⟨Z1471,(R (R Z5620 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2607,(R Z6642 u47 47),Z2607,Z2607⟩,⟨Z3386,Z7462,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R Z7509 u47 47),(R u65 Z22 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4518 u103 103),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5640 u32 32) u96 96) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2670,(R Z6712 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),Z3696,(R Z7732 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,(R (R Z5780 u106 106) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2784 117),Z6917,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1174,(R (R Z5241 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2045,Z6118,Z2045,Z2045⟩,⟨(R u121 Z2931 121),(R Z7123 u44 44),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4303 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1330,(R Z5538 u103 103),Z1330,Z1330⟩,⟨(R u110 Z2322 110),(R Z6430 u44 44),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u110 Z3200 110),(R Z7338 u44 44),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,(R Z7556 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,(R Z4584 u106 106),Z888,Z888⟩,⟨Z1573,(R Z5661 u103 103),Z1573,Z1573⟩,⟨(R Z2714 u124 124),(R Z6778 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3741,(R (R Z7790 u44 44) u64 64),(R u78 Z263 78)⟩,⟨Z1081,(R Z5033 u124 124),Z1081,Z1081⟩,⟨(R u68 Z1860 68),Z5837,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),Z6953,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z500,(R (R Z4072 u32 32) u96 96),Z500,Z500⟩,⟨(R Z1207 u32 32),(R Z5300 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1379 91),(R (R Z5592 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6494,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3263,(R Z7390 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3593,(R (R Z7626 u44 44) u64 64),(R u4 Z144 4)⟩,⟨(R Z942 u27 27),Z4676,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1692 65),Z5701,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z6828 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3789,(R Z7832 u64 64),(R Z332 u103 103)⟩,⟨Z1118,(R (R Z5121 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1919 u103 103),Z5986,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2891,(R Z7004 u44 44),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z554 4),Z4154,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1253 57),Z5359,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2215 u47 47),Z6294,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7201 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,(R (R (R Z4443 u32 32) u96 96) u112 112),Z716,Z716⟩,⟨(R u91 Z1422 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6577,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R Z7429 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3647,(R Z7677 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R Z4939 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,(R (R Z5737 u103 103) u112 112),Z1761,Z1761⟩,⟨(R u117 Z2752 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨(R u110 Z1968 110),Z6053,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2909,(R Z7050 u47 47),Z2909,Z2909⟩⟩,⟨⟨Z615,Z4240,Z615,Z615⟩,⟨Z1299,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨Z2237,Z6362,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z744,(R (R Z4462 u32 32) u96 96),Z744,Z744⟩,⟨Z1476,(R (R Z5624 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2611,(R Z6654 u44 44),Z2611,Z2611⟩,⟨Z3415,(R Z7473 u64 64),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3424,(R (R Z7480 u44 44) u47 47),(R u1 Z10 1)⟩,⟨Z749,(R Z4469 u103 103),Z749,Z749⟩,⟨Z1497,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1497,Z1497⟩,⟨Z2639,(R Z6670 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z172 68),Z3674,(R Z7692 u44 44),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),Z4973,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1771,(R Z5748 u103 103),Z1771,Z1771⟩,⟨(R u53 Z2757 53),(R Z6900 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1153,(R Z5184 u124 124),Z1153,Z1153⟩,⟨(R Z1998 u47 47),Z6077,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7079 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4262 u32 32) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1309,(R (R Z5515 u32 32) u96 96),Z1309,Z1309⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6381 u44 44),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7290 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7519 u47 47),(R u65 Z27 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4530 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1535,(R (R Z5645 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2677,(R Z6728 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),Z3713,(R Z7747 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z4998,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),(R Z5788 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,(R Z6929 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1179,(R (R Z5246 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2068,Z6145,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R Z7136 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R Z4378 u103 103),Z645,Z645⟩,⟨Z1339,(R Z5550 u106 106),Z1339,Z1339⟩,⟨(R u110 Z2330 110),Z6454,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3233 u64 64),(R Z7357 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3550,(R Z7566 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨Z1593,(R Z5667 u106 106),Z1593,Z1593⟩,⟨(R u53 Z2721 53),(R Z6792 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3761,(R (R Z7809 u44 44) u47 47),Z281⟩,⟨Z1098,Z5076,Z1098,Z1098⟩,⟨Z1871,(R Z5854 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2847 117),(R Z6970 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4092,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1218,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1218,Z1218⟩,⟨(R u121 Z2128 121),(R Z6232 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),(R Z7185 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u91 Z1387 91),(R (R Z5597 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6526,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7398,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3602,Z7643,(R u4 Z155 4)⟩,⟨(R u91 Z958 91),Z4692,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1706,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1706,Z1706⟩,⟨(R u117 Z2740 117),(R Z6845 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3806,(R (R Z7841 u47 47) u64 64),(R u4 Z340 4)⟩,⟨Z1125,(R (R Z5126 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2896,(R Z7022 u44 44),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1271 121),(R Z5378 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6314,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z7237 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4448 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1449,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1449,Z1449⟩,⟨Z2581,Z6602,Z2581,Z2581⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R Z7488 u64 64),(R u1 Z14 1)⟩,⟨Z753,Z4483,Z753,Z753⟩,⟨Z1505,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨Z2662,(R Z6682 u44 44),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z176 1),Z3682,(R Z7711 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,(R Z5756 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2761 53),Z6907,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1160,(R Z5232 u124 124),Z1160,Z1160⟩,⟨Z2030,(R Z6090 u47 47),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7090 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4274 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1316,(R (R Z5519 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6398 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3180 u64 64),Z7298,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z7526 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4547 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),(R (R Z5649 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2684,Z6734,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3721,(R (R Z7760 u44 44) u47 47),Z228⟩,⟨(R u117 Z1065 117),(R (R Z5005 u103 103) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2810 53),Z6936,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3922 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1183,(R Z5264 u103 103),Z1183,Z1183⟩,⟨(R Z2079 u103 103),Z6162,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2940 121),(R Z7157 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4410 u124 124),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1370 91),(R Z5570 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6471,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3244,(R Z7369 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3581,Z7586,(R u4 (R u1 Z91 1) 4)⟩,⟨Z913,Z4632,Z913,Z913⟩,⟨(R u91 Z1597 91),(R Z5692 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2725 53),(R Z6801 u44 44),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,Z3776,(R Z7817 u64 64),Z304⟩,⟨Z1105,(R Z5104 u103 103),Z1105,Z1105⟩,⟨(R u53 Z1887 53),Z5958,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2871,(R Z6987 u44 44),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z531 91),Z4106,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1230 u96 96),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6254,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),Z7191,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,(R (R Z4436 u32 32) u96 96),Z705,Z705⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6549 u44 44),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3327,Z7412,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R Z7655 u44 44),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z4708,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1729,(R Z5719 u103 103),Z1729,Z1729⟩,⟨(R u117 Z2744 117),(R Z6855 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3827,(R (R Z7848 u44 44) u64 64),(R u4 Z347 4)⟩,⟨Z1129,(R Z5135 u124 124),Z1129,Z1129⟩,⟨Z1951,(R Z6026 u64 64),Z1951,Z1951⟩,⟨Z2902,(R (R Z7030 u44 44) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z586 68),(R Z4212 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1279 121),Z5403,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z6330 u44 44),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7254 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z736,(R (R Z4453 u32 32) u96 96),Z736,Z736⟩,⟨Z1461,(R (R Z5617 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2601,Z6622,Z2601,Z2601⟩,⟨Z3382,(R Z7456 u44 44),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7502,(R u1 Z18 1)⟩,⟨Z758,Z4512,Z758,Z758⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2667,(R (R Z6706 u47 47) u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3688,(R Z7725 u44 44),(R u1 Z186 1)⟩,⟨Z1018,(R (R Z4985 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1805,(R (R Z5776 u106 106) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2781 117),(R Z6912 u44 44),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1165,(R (R Z5238 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2038,Z6106,Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z7112,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4294,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1327,Z5528,Z1327,Z1327⟩,⟨(R (R Z2318 u46 46) u47 47),Z6422,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u110 Z3196 110),(R Z7306 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R Z7534 u44 44),Z35⟩,⟨Z882,(R Z4566 u106 106),Z882,Z882⟩,⟨Z1567,(R (R Z5653 u103 103) u106 106),Z1567,Z1567⟩,⟨Z2699,(R Z6761 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R Z253 u14 14),Z3737,(R Z7781 u64 64),(R Z253 u14 14)⟩,⟨Z1076,(R (R Z5014 u106 106) u112 112),Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5830,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z6941 u44 44),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4058,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1203 u32 32),Z5281,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R Z7165 u44 44),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4424 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1375 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2440,(R Z6490 u64 64),Z2440,Z2440⟩,⟨Z3259,Z7386,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3587,(R Z7617 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,Z4648,Z917,Z917⟩,⟨Z1659,Z5698,Z1659,Z1659⟩,⟨(R u53 Z2729 53),Z6823,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,Z3784,(R Z7825 u44 44),Z328⟩,⟨Z1115,(R (R Z5118 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z5974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),(R Z6998 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4138 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1234 u96 96),(R (R (R Z5349 u32 32) u96 96) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6284 u47 47),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2999,(R Z7197 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z710,(R (R Z4440 u32 32) u96 96),Z710,Z710⟩,⟨Z1409,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6566 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,(R Z7672 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z982 4),(R (R Z4924 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1744,(R Z5730 u103 103),Z1744,Z1744⟩,⟨(R u117 Z2749 117),(R Z6873 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1134,(R Z5144 u103 103),Z1134,Z1134⟩,⟨(R u110 Z1961 110),Z6042,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2906,Z7038,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z592 68),(R Z4228 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1291,(R Z5409 u124 124),Z1291,Z1291⟩,⟨Z2234,Z6350,Z2234,Z2234⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7264 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z740,(R (R (R Z4458 u32 32) u96 96) u124 124),Z740,Z740⟩,⟨Z1472,(R (R Z5621 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2608,Z6646,Z2608,Z2608⟩,⟨Z3390,Z7466,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,Z7510,(R u65 Z23 65)⟩,⟨(R Z780 u14 14),(R Z4519 u103 103),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1531,(R (R Z5641 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2671,Z6716,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3707,Z7733,(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R (R Z4989 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1816 u103 103),(R Z5781 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2785 117),Z6922,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1175,(R (R Z5242 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2047,Z6122,Z2047,Z2047⟩,⟨(R u121 Z2932 121),(R Z7125 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,(R (R Z4370 u32 32) u96 96),Z637,Z637⟩,⟨Z1335,(R Z5540 u103 103),Z1335,Z1335⟩,⟨(R u110 Z2323 110),Z6442,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u110 Z3203 110),(R Z7340 u47 47),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3543,(R (R Z7558 u44 44) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z892,Z4590,Z892,Z892⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5662 u103 103),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2715,Z6780,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z268 78),Z3756,(R (R Z7795 u47 47) u64 64),(R u78 Z268 78)⟩,⟨Z1087,Z5034,Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5838 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2834 117),(R Z6954 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z506,(R Z4078 u103 103),Z506,Z506⟩,⟨(R Z1208 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6206,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),Z7178,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1381 91),(R (R Z5593 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6502,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3292,(R (R Z7391 u44 44) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3594,(R (R Z7631 u47 47) u64 64),(R u4 Z145 4)⟩,⟨(R u91 Z948 91),Z4678,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1694 65),(R Z5702 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),Z6833,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z333 u103 103),Z3791,(R (R Z7834 u44 44) u47 47),(R Z333 u103 103)⟩,⟨Z1119,(R (R Z5122 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨Z2892,(R Z7006 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z557 4),Z4166,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1254 57),Z5362,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,Z6298,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z7214 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z717,(R (R (R Z4444 u32 32) u96 96) u112 112),Z717,Z717⟩,⟨(R u91 Z1423 91),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6578,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,(R Z7431 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3649,(R (R Z7679 u44 44) u47 47),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),Z4946,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1762 u106 106),(R (R Z5740 u103 103) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,(R (R Z6882 u47 47) u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3840,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1143,Z5163,Z1143,Z1143⟩,⟨Z1973,Z6054,Z1973,Z1973⟩,⟨Z2910,(R Z7052 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z618,(R Z4242 u124 124),Z618,Z618⟩,⟨Z1300,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7278 u44 44),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z745,(R (R Z4463 u32 32) u96 96),Z745,Z745⟩,⟨Z1485,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1485,Z1485⟩,⟨Z2613,(R Z6661 u47 47),Z2613,Z2613⟩,⟨Z3417,(R Z7474 u44 44),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R (R Z7482 u44 44) u64 64),(R u1 Z11 1)⟩,⟨Z750,(R Z4471 u103 103),Z750,Z750⟩,⟨Z1498,(R (R Z5630 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2649,(R Z6671 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),Z3675,(R Z7694 u47 47),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),Z4977,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1773,(R Z5749 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1155,(R (R Z5195 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2000,Z6078,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R Z7081 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4263 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1310,(R (R Z5516 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6382 u44 44),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7291 u47 47) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7520,(R u65 Z28 65)⟩,⟨Z811,(R Z4534 u103 103),Z811,Z811⟩,⟨(R u78 Z1536 78),(R (R Z5646 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2680,(R Z6730 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z218 65),Z3716,(R Z7753 u64 64),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z5000,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z5794,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R Z6931 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1180,(R Z5248 u106 106),Z1180,Z1180⟩,⟨Z2072,Z6146,Z2072,Z2072⟩,⟨(R u121 Z2937 121),(R Z7144 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z651,(R Z4382 u106 106),Z651,Z651⟩,⟨Z1340,Z5557,Z1340,Z1340⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7361 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7567,Z88⟩,⟨Z903,Z4614,Z903,Z903⟩,⟨Z1594,(R Z5677 u124 124),Z1594,Z1594⟩,⟨(R u53 Z2722 53),Z6795,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z301,Z3762,(R Z7810 u44 44),Z301⟩,⟨Z1101,(R Z5077 u103 103),Z1101,Z1101⟩,⟨(R u53 Z1874 53),(R Z5857 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2857 u103 103),Z6976,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z519 u27 27),Z4098,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1221,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1221,Z1221⟩,⟨(R Z2131 u106 106),Z6234,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2954 57),(R Z7187 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4433 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),(R Z6530 u64 64),(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7406 u44 44),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3603,(R Z7647 u44 44),(R u4 Z156 4)⟩,⟨(R u91 Z961 91),Z4702,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1712,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1712,Z1712⟩,⟨(R u117 Z2741 117),(R Z6847 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3808,(R Z7842 u64 64),(R u4 Z341 4)⟩,⟨Z1126,(R Z5127 u103 103),Z1126,Z1126⟩,⟨(R Z1945 u46 46),(R Z6010 u44 44),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2899,(R Z7024 u47 47),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z580 68),Z4192,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5379 u106 106) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z6318,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7245 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4449 u32 32) u96 96),Z733,Z733⟩,⟨Z1450,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1450,Z1450⟩,⟨Z2582,Z6606,Z2582,Z2582⟩,⟨Z3376,(R Z7443 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,Z7499,(R u1 Z15 1)⟩,⟨Z754,Z4494,Z754,Z754⟩,⟨Z1507,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨Z2663,(R (R Z6685 u44 44) u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),Z3683,(R Z7717 u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R (R Z4982 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1788,(R (R Z5758 u106 106) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2762 53),Z6908,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1161,(R (R Z5235 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2032,Z6094,Z2032,Z2032⟩,⟨(R u57 Z2925 57),(R Z7092 u47 47),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4278,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1317,(R (R Z5520 u32 32) u96 96),Z1317,Z1317⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6402,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7299,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R Z7528 u47 47),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4548 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2689,Z6742,Z2689,Z2689⟩⟩,⟨⟨(R Z249 u14 14),Z3722,(R (R Z7762 u44 44) u64 64),(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),(R Z5006 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R Z5818 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z6937,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z3923 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1185,(R (R Z5265 u103 103) u124 124),Z1185,Z1185⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6166 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),Z7161,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4421 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1372 91),Z5575,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6474 u44 44),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3246,(R Z7382 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R Z7587 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z914,(R Z4638 u124 124),Z914,Z914⟩,⟨(R u91 Z1598 91),Z5693,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2726 53),(R Z6803 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z306,Z3778,(R Z7818 u44 44),Z306⟩,⟨Z1108,(R (R Z5115 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u53 Z1888 53),Z5962,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2878,(R Z6989 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z535 91),(R Z4110 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1231,(R (R Z5346 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2161 u46 46),Z6262,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2979 121),Z7192,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,(R (R Z4437 u32 32) u96 96),Z706,Z706⟩,⟨(R u91 Z1392 91),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6550 u44 44),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z7413,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R Z7657 u47 47),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z4714,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1734,(R Z5720 u103 103),Z1734,Z1734⟩,⟨(R u117 Z2745 117),(R Z6864 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R (R Z7852 u47 47) u64 64),(R u4 Z351 4)⟩,⟨Z1130,(R (R Z5138 u103 103) u106 106),Z1130,Z1130⟩,⟨(R u110 Z1952 110),Z6030,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2903,(R Z7034 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1280 121),Z5404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z6340 u47 47),Z2230,Z2230⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7256 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z737,(R (R Z4454 u32 32) u96 96),Z737,Z737⟩,⟨Z1469,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨Z2602,(R Z6626 u64 64),Z2602,Z2602⟩,⟨Z3384,(R Z7458 u47 47),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7506,(R u65 Z20 65)⟩,⟨Z765,(R (R Z4513 u103 103) u106 106),Z765,Z765⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5638 u32 32) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2668,(R (R Z6708 u47 47) u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z193 1),Z3691,(R (R Z7726 u44 44) u64 64),(R u1 Z193 1)⟩,⟨Z1023,(R (R Z4986 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1813 u103 103),(R Z5777 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2782 117),(R Z6914 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1167,(R (R Z5239 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2041,Z6110,Z2041,Z2041⟩,⟨(R u57 Z2929 57),(R Z7113 u44 44),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4295,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1328,(R (R Z5532 u103 103) u106 106),Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u47 47),Z6425,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3197,(R Z7319 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3534,(R Z7547 u44 44),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,(R Z4568 u106 106),Z885,Z885⟩,⟨Z1568,(R Z5654 u103 103),Z1568,Z1568⟩,⟨Z2704,(R Z6763 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R Z254 u14 14),Z3738,(R Z7786 u64 64),(R Z254 u14 14)⟩,⟨Z1078,(R Z5017 u106 106),Z1078,Z1078⟩,⟨(R u68 Z1857 68),Z5831,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z6943 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4066,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1205,Z5283,Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R (R Z7166 u44 44) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1376 91),(R (R Z5590 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2443,(R Z6491 u64 64),Z2443,Z2443⟩,⟨Z3260,(R Z7387 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R Z7622 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z938 u27 27),(R Z4658 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),(R Z5699 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2731 53),(R Z6824 u44 44),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z329 u103 103),Z3786,(R (R Z7826 u44 44) u64 64),(R Z329 u103 103)⟩,⟨Z1116,(R (R Z5119 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2885 u64 64),(R Z7000 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4140 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1235,(R (R Z5350 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2212 u44 44) u47 47),Z6286,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u57 Z3000 57),(R Z7199 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z711,(R (R (R Z4441 u32 32) u96 96) u112 112),Z711,Z711⟩,⟨Z1410,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R Z7422 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R Z7673 u44 44),(R u68 Z165 68)⟩,⟨(R u4 Z984 4),Z4935,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1750,(R (R Z5733 u103 103) u112 112),Z1750,Z1750⟩,⟨(R u117 Z2750 117),(R (R Z6875 u44 44) u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1135,(R Z5149 u106 106),Z1135,Z1135⟩,⟨(R u110 Z1965 110),Z6046,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2907,Z7042,Z2907,Z2907⟩⟩,⟨⟨Z599,Z4232,Z599,Z599⟩,⟨Z1294,(R Z5412 u124 124),Z1294,Z1294⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7271 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z741,(R (R (R Z4460 u32 32) u96 96) u124 124),Z741,Z741⟩,⟨Z1473,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1473,Z1473⟩,⟨Z2609,(R Z6652 u64 64),Z2609,Z2609⟩,⟨Z3412,(R Z7467 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R Z7511 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4520 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),(R (R Z5642 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2673,Z6719,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3708,(R Z7736 u44 44),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R (R Z4990 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1817 u103 103),(R Z5782 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2786 117),Z6923,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1176,(R (R Z5243 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2050,Z6126,Z2050,Z2050⟩,⟨(R u121 Z2933 121),(R Z7127 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,(R (R Z4372 u32 32) u96 96),Z639,Z639⟩,⟨Z1336,(R Z5542 u106 106),Z1336,Z1336⟩,⟨(R u110 Z2325 110),(R Z6446 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3206,(R Z7342 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,(R Z7559 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨Z895,Z4592,Z895,Z895⟩,⟨(R u91 Z1590 91),(R Z5663 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2716 u124 124),Z6781,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3758,(R Z7796 u64 64),(R u78 Z269 78)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R (R Z5844 u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2836 117),Z6964,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4080 u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1209,(R Z5329 u103 103),Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z6210,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7179,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1384 91),(R (R Z5594 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2450 u112 112),Z6509,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7395 u47 47),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3595,(R Z7632 u64 64),(R u4 Z152 4)⟩,⟨(R u91 Z952 91),(R Z4682 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1698 65),Z5704,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z6838 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3800,(R Z7835 u44 44),Z334⟩,⟨Z1121,(R (R Z5123 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨Z2893,(R Z7008 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z560 4),Z4172,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5364 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z7226 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z719,(R (R Z4445 u32 32) u96 96),Z719,Z719⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2560,(R Z6582 u44 44),Z2560,Z2560⟩,⟨Z3357,(R Z7433 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R (R Z7681 u44 44) u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R (R Z4966 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1763 u106 106),(R (R Z5744 u103 103) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2754 53),(R Z6883 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1146,Z5168,Z1146,Z1146⟩,⟨Z1981,Z6062,Z1981,Z1981⟩,⟨Z2911,(R Z7067 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z619,Z4247,Z619,Z619⟩,⟨Z1302,(R (R Z5512 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z746,(R (R Z4464 u32 32) u96 96),Z746,Z746⟩,⟨Z1487,(R (R Z5626 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2623,(R Z6662 u47 47),Z2623,Z2623⟩,⟨Z3418,(R Z7476 u47 47),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37576 ok37576)
