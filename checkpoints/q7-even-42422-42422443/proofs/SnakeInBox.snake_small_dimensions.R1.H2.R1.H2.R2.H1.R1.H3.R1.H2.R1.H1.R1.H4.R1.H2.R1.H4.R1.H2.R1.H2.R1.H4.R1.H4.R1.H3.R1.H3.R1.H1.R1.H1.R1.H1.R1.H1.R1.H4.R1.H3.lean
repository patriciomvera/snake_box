import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26258 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 123155906297886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1135030259722158176) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 103364159832086) (lf 8389500973) (lf 8389500973))) (node (node (lf 7379454317793767374980) (lf 95666571755566) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 11677630510) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 15235022880) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 114361021104176) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 1089656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 113257751363638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 5903597691702104670220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204243271870)) (node (node (lf 52229017165839) (lf 1035926877187244060) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 103363622961166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 963857189729648670) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022420478901846028) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 7010591498306157215776) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 963869285229969460) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 1008901982096457774) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728659) (lf 1022418282294476848) (lf 1728659) (lf 1728659)) (node (lf 138554908639412) (lf 972878680890736696) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 963853893275631750) (lf 125351037140999) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 131949449314358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980386013) (lf 87970325725196) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 12819095695) (lf 14362001436) (lf 12819095695) (lf 12819095695)) (node (lf 69823216705591) (lf 139653278580836) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 6789122476433113088020) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 98967589650476) (lf 3959791659) (lf 3959791659)) (node (lf 120960239304844) (lf 1022418280415428628) (lf 120960239304844) (lf 120960239304844)) (node (lf 9372026984762097385646) (lf 118757993938976) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957263) (lf 131950321729590) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 138550545711156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587207) (lf 1044959920468590648) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 114361960628286) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 8855364999165921312826) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690051153) (lf 9396011020) (lf 53332690051153) (lf 53332690051153)) (lf 3326231)) (node (node (lf 1008894837821472912) (lf 117655797940252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650795946142) (lf 9371909873022863589454) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500738601) (lf 8560136008302017871892) (lf 66527500738601) (lf 66527500738601)) (lf 3244369))) (node (node (node (lf 598057) (lf 837756401169678366) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 1080958476622889004) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 124804636852246) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 8560118003799113007142) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 102263642062906) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1026922976333217846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068102) (lf 15235334214) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104597410012) (lf 972891875030270032) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 18143888187405) (lf 86867055984668) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104750433446281258) (lf 123159127523406) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709622460577) (lf 7674566188674247294990) (lf 123709622460577) (lf 123709622460577)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 94568603549726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 125352379449428) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 127553281785876) (lf 909355) (lf 909355)) (lf 3162463)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 10604183582) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 1135032458745413732) (lf 7047028807) (lf 7047028807)) (node (lf 16175177901) (lf 107762206408726) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171595) (lf 927837189810274350) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488486564) (lf 126455514972206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948497) (lf 1022420480512458788) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 127555160834096) (lf 8389599349) (lf 8389599349))) (node (node (lf 98966046916740) (lf 16912523388) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 8053751862) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687640) (lf 5903624713299868942348) (lf 123159866687640) (lf 123159866687640)) (lf 3514795)) (node (node (lf 52231030431767) (lf 442396) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399665325) (lf 138552827412566) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 108861181181966) (lf 134705543946405) (lf 134705543946405)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 8486529181489698734110) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1044959917515800588) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 101165807632416) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 98964099989511) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 12080037940) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995625029) (lf 1022435874480783408) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 104466221613116) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 138547525812308) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 12482936890) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825498701911) (lf 6936804511016068513804) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 53328528793625) (lf 16107044892) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638307647519) (lf 139653412798566) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394278) (lf 87970862596116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 113261241024556) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1022431474555158548) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 10738188320) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 1026919677798547508) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 1044959920737026108) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496542763149099064) (lf 127556100358206) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563877013) (lf 1144039658604183652) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 1135009369000935482) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332689952801) (lf 666610816484802574) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 123156108083344) (lf 1144037459110920220) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 9298239990318203011150) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 104463537258516) (lf 132506789404901) (lf 132506789404901)) (lf 3391829))) (node (node (node (lf 1384583) (lf 10604306462) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 927837185984872494) (lf 97318390292645) (lf 97318390292645)) (node (lf 114363102445710) (lf 1022408385615937568) (lf 114363102445710) (lf 114363102445710)) (node (lf 974899) (lf 108862791794726) (lf 974899) (lf 974899))) (node (node (lf 1220755) (lf 1089620) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 688182) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 13959454800) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139544861982818492) (lf 127557308317776) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 51129505521677) (lf 86869471903772) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107371) (lf 13825409102) (lf 12685107371) (lf 12685107371)) (node (lf 123709823778976) (lf 87970459942926) (lf 123709823778976) (lf 123709823778976)) (lf 3457327)) (node (node (lf 125906229436579) (lf 783713204634501150) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 8855446079352376918102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 7969714098252183502870) (lf 1958125) (lf 1958125)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 8412643126002923978782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 1022395190134030348) (lf 5973352521) (lf 5973352521)) (node (lf 2072813) (lf 118757322850326) (lf 2072813) (lf 2072813))) (node (node (lf 9887580933094851559428) (lf 1080959577141149742) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488437388) (lf 139649654702126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 8117423177522647384120) (lf 8389566565) (lf 8389566565))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 1080981565829988406) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 7231790286609372577804) (lf 1810643) (lf 1810643)) (lf 3227913)) (node (node (lf 10805829783) (lf 139646432886812) (lf 10805829783) (lf 10805829783)) (node (lf 103916332548268) (lf 131956428636256) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003056068993060733092) (lf 990869989656068110) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9371981904228622581790) (lf 11879653541) (lf 11879653541)) (node (lf 14027366541) (lf 1022418280012775438) (lf 14027366541) (lf 14027366541)) (node (lf 16175194319) (lf 8117423164328507850784) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600770206283894702214) (lf 442375) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904807) (lf 113261777895476) (lf 105015105904807) (lf 105015105904807)) (node (lf 51133264076821) (lf 1022420481854636088) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800631) (lf 936852082894962748) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 8117423153333391573004) (lf 69825498701855) (lf 69825498701855)) (lf 3227925)) (node (node (lf 87046200935750735069642768) (lf 1135020364117164060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911243935) (lf 16912449656) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 6789149498030877360148) (lf 62129454243941) (lf 62129454243941)) (lf 3260743))) (node (node (node (lf 139271) (lf 95666437472284) (lf 139271) (lf 139271)) (node (lf 11745452195) (lf 125355869110316) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 1022407285433204758) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057660081) (lf 101166076067876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 927843786880041018) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8486529193584326639668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038389123694614) (lf 1022431477373730878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 13154107460) (lf 2072701) (lf 2072701))) (node (node (lf 12550660243) (lf 1135039056419192944) (lf 12550660243) (lf 12550660243)) (node (lf 12416614552) (lf 9371909862027747311674) (lf 12416614552) (lf 12416614552)) (node (lf 53332287299617) (lf 6936651389728249266190) (lf 53332287299617) (lf 53332287299617)) (lf 3326241)) (node (node (lf 12013838499) (lf 1080990361923141660) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1080981565829988436) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 936830092662407188) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215))) (node (node (node (lf 1384581) (lf 1080950781048127518) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 1135002771930923054) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1022421579755667488) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8117396151526836600880) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 15435874358) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 14496325720) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 127557845188696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51131384569877) (lf 11677319196) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 15033172052) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 7674638246268285353998) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 125906229502117) (lf 86867056181278) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 1080981566367072342) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 91269531746326) (lf 1958059) (lf 1958059)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 1008893184392724510) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1022407284762116108) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 91270202834976) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 12080685108) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1026916379263664174) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761491) (lf 1022431475763118118) (lf 1761491) (lf 1761491)) (node (lf 7852433461) (lf 891813887597920312) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 113257751363591) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 1035953265466703926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555767837) (lf 6789122472035066576908) (lf 53332555767837) (lf 53332555767837)) (lf 3195149)) (node (node (lf 105014166282391) (lf 1135009369000722460) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150149804) (lf 126459138850916) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798918) (lf 5903633724897170210836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195197))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 95669054717996) (lf 15637815465) (lf 15637815465)) (node (lf 14832672909) (lf 1022405086275698708) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 891800693458386976) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 9060384822) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 125356405981236) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 1022431476971077688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 8560280145480326545468) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 117656804851798) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 69825364353055) (lf 114358605185036) (lf 69825364353055) (lf 69825364353055)) (lf 3211543)) (node (node (lf 10625756950164750401552) (lf 8053751836) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015844126878) (lf 113257751412814) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 7231952420594004721684) (lf 66528037642341) (lf 66528037642341)) (lf 3457359))) (node (node (node (lf 204817) (lf 102263507337244) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 1022425977131155478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8892402629997261095088) (lf 6789194543922755797030) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 1026922978548154426) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 12482723894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 118760544075846) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1532063) (lf 139646433427463) (lf 1532063) (lf 1532063)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 12986944727638820388896) (lf 6493974567954688507918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309861)) (node (node (lf 8338730055520019054755) (lf 1135039055815114780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 123153356161108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 990873288190951444) (lf 893027) (lf 893027)) (lf 3211609))) (node (node (node (lf 1646737) (lf 11543814188) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 837765193840148526) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540187664) (lf 1022435873407041568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 104465416306736) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 17046683702) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 811102) (lf 66526426865689) (lf 66526426865689)) (lf 17114775790)) (node (node (lf 18144022421519) (lf 98959670804508) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 983124) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 8117396132835138928654) (lf 1859747) (lf 1859747)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 837756400163045406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 8855464099248444571744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 7969822184643240591382) (lf 7584194661) (lf 7584194661)) (lf 3424615))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 125354929586206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 9372081019704308629600) (lf 4899528773) (lf 4899528773)) (node (lf 16175177957) (lf 7969849206241004863510) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 837765197128482862) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 117659421818926) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 1022408385884373028) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 118759067680816) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 983047) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 117653516222518) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709622509769) (lf 6493893502061884063756) (lf 123709622509769) (lf 123709622509769)) (lf 3162371)) (node (node (lf 52231030448159) (lf 1080962874132037660) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570810909) (lf 126458199326806) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 855762000834707470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 8855446048566051340318) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1022425976460066828) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 7674674284960909033504) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370651179753903570950) (lf 1026919680013271092) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 9298167915131978907694) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076883) (lf 1022424879364341808) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 131950455947348) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 138546787582006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072797) (lf 90169349013516) (lf 2072797) (lf 2072797)) (lf 3211535)) (node (node (lf 855771900802154638) (lf 15033171996) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576082975) (lf 131956831289446) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863)) (lf 3227973))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 11543167020) (lf 3959808043) (lf 3959808043)) (node (lf 129756332327052) (lf 828743703551475732) (lf 129756332327052) (lf 129756332327052)) (node (lf 1974385) (lf 990879885260718112) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 8926462006) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 139650057355316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 12348842040) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 118760007204926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 125353252028516) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 927843785873408058) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051105) (lf 127552744914956) (lf 53332690051105) (lf 53332690051105)) (lf 3490077)) (node (node (lf 123156108132504) (lf 1144031961552699420) (lf 123156108132504) (lf 123156108132504)) (node (lf 1144019321196232862) (lf 1008919574282502222) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642313) (lf 103364025614356) (lf 66528037642313) (lf 66528037642313)) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 10603446277) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 98967723868206) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 1044959918186889238) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 101166210285606) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1144016568994218042) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 102262634922038) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 1022435876628267088) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104597409980) (lf 118761215164496) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 33537319477269) (lf 963857187447488540) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104751532957909034) (lf 125358150811726) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709823844560) (lf 7969714093854136991758) (lf 123709823844560) (lf 123709823844560)) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 7895981169550786134046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 126451891093588) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 6789122477532624715798) (lf 811051) (lf 811051)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 138549069316126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 9298240003512342544486) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 108861718052886) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 95666437783598) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 131953073193006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1022425978070679588) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131109) (lf 7969840217733447778360) (lf 8121131109) (lf 8121131109))) (node (node (lf 98966248267908) (lf 16912449543) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 138546787287094) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 6051198665889813790732) (lf 119311374549144) (lf 119311374549144)) (lf 3383707)) (node (node (lf 52231030431759) (lf 117653515976732) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 114358739402766) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309881))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8855464062964560855070) (lf 11879653543) (lf 11879653543)) (node (lf 1486230763019452426) (lf 15234859020) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7449731119) (lf 846764697184600096) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124972175) (lf 102263507337270) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 98961684086836) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995624981) (lf 1022438073504071728) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 107764756545596) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 139647037456468) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 117660227125306) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001951) (lf 101164465455116) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 53328528793617) (lf 983068) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216672815) (lf 16107110512) (lf 69823216672815) (lf 69823216672815)) (node (lf 8781695141208057757862) (lf 7231862348601457147924) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162439))) (node (node (node (lf 1237127) (lf 8925921287) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 11543412780) (lf 11611234467) (lf 11611234467)) (node (lf 44535523139655) (lf 1044959918052671508) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 127554087092256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688721) (lf 98964100251700) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151174) (lf 12617277500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 108864805060676) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 1144039658738401380) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 8412679170193105797178) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800657) (lf 81373390077966) (lf 53332555800657) (lf 53332555800657)) (lf 3211553)) (node (node (lf 2617548835) (lf 1035953265466703900) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1135020364117508174) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110461640) (lf 107762072190996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424597))) (node (node (node (lf 1646727) (lf 927828393717252126) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 95663149203502) (lf 103915728511147) (lf 103915728511147)) (node (lf 130855844044942) (lf 1022413883174158368) (lf 130855844044942) (lf 130855844044942)) (node (lf 811059) (lf 118758396592166) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1106004) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 14362001462) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 15235416144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 990910671586295896) (lf 2089087) (lf 2089087))) (node (node (lf 51131384602653) (lf 11543085084) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325107) (lf 138552290541646) (lf 12819325107) (lf 12819325107)) (node (lf 123709555343520) (lf 90169483231246) (lf 123709555343520) (lf 123709555343520)) (lf 3506479)) (node (node (lf 99517413531813) (lf 98966650126366) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1008923972329013334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 8117288050842128351254) (lf 1941731) (lf 1941731)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 8486430102297896402974) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022398488668962828) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 120956346138646) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 1144009971924451374) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 927837186387722286) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 15235055652) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 855785090578890808) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517438318590189256710) (lf 113258758045774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 117655797940278) (lf 103915996881045) (lf 103915996881045)) (node (lf 1802450) (lf 81373255860236) (lf 1802450) (lf 1802450)) (lf 3260681)) (node (node (lf 10805829775) (lf 12482723868) (lf 10805829775) (lf 10805829775)) (node (lf 138551150198964) (lf 15033368672) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 120955809267726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 9298239963929923944478) (lf 12416524453) (lf 12416524453)) (node (lf 15906611409) (lf 1022431474152505358) (lf 15906611409) (lf 15906611409)) (node (lf 16175194287) (lf 855771896439357472) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 1105974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 12080283700) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 1022421581366280248) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 114361826410556) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1035945570965700694) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 131953878499386) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 69825364418639) (lf 855760901323079692) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 10625756950164884652056) (lf 123151745450012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140200551866543) (lf 17046683768) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 96766955749396) (lf 66527500755045) (lf 66527500755045)) (lf 3293511))) (node (node (node (lf 204807) (lf 98964972404764) (lf 204807) (lf 204807)) (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 52232104534087) (lf 1022408384944848918) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789224625) (lf 103365099356196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 102263507550266) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 8855464075059188760628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748167) (lf 15235268670) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 127556503011396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302675) (lf 1135039056553410672) (lf 1302675) (lf 1302675)) (node (lf 101716906541208) (lf 1008908579166224442) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944728738600517712) (lf 7305586271203111387150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 11476983971) (lf 126451891093532) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 117655797940308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1080992019110232232) (lf 114359142055956) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599))) (node (node (node (lf 1646725) (lf 1134993976576671774) (lf 1646725) (lf 1646725)) (node (lf 103915460059277) (lf 1144009971319881774) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 1022424878290599968) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 8560118009296671146032) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 15033475168) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 16107044918) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769431) (lf 15235481688) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 14764720220) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51131384569869) (lf 95663149137948) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 15301640276) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 96766553096206) (lf 1876195) (lf 1876195)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 1035914782559354910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1135024762164019286) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 96767089967126) (lf 1859755) (lf 1859755)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 8412679154799943008286) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022408384273760268) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 7674638256163890004000) (lf 8523751535) (lf 8523751535))) (node (node (lf 25840603766799) (lf 927840488210939956) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 8486466139891008454702) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1022435873809694758) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 7969930289725995352120) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171548823) (lf 117656804573268) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 1080989262411497526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 7010483400919983849484) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 105014166282383) (lf 1144016568389681180) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 6789077440436839301140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 783720898799976492) (lf 15637881001) (lf 15637881001)) (node (lf 15906414733) (lf 1022407285298987028) (lf 15906414733) (lf 15906414733)) (node (lf 17114718415) (lf 936836689732173856) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 117653515976709) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 126455917625396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726246480931749908) (lf 1022435875017654328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 120958896275516) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1135024762902249558) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 927843783457488954) (lf 31339772813353) (lf 31339772813353)) (node (lf 12913153249393488019486) (lf 972854491634925580) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227927)) (node (node (lf 123705863954585) (lf 139646433132572) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650796044462) (lf 8855401038958056620110) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 8117396136133673811988) (lf 62129454227529) (lf 62129454227529)) (lf 3490127))) (node (node (node (lf 335889) (lf 229383) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 7896134299634698403884) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 1022431474689376278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367919390896) (lf 8560081975002093977638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 1080966174076698682) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 927843783054671926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 15235317828) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 120959567364166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1532051) (lf 1144052852877934716) (lf 1532051) (lf 1532051)) (node (lf 94905178124558541550665770) (lf 1135009369001230394) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890961617) (lf 6789122473134578204686) (lf 123709890961617) (lf 123709890961617)) (lf 3162407)) (node (node (lf 1351717) (lf 1144046255204073500) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1135030259721961556) (lf 15369543875) (lf 15369543875)) (node (lf 1007725) (lf 8560280123490093989908) (lf 1007725) (lf 1007725)) (lf 3227993))) (node (node (node (lf 1384601) (lf 11543830572) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 8412553062806469427246) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078722576) (lf 124805307940896) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023635) (lf 107763951239216) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 113255335444534) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1859678) (lf 66526963769417) (lf 66526963769417)) (lf 140204243271870)) (node (node (lf 34636831121431) (lf 12080021532) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860077) (lf 16912449620) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 828740403070435342) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 1368103) (lf 113260301500446) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8855473106447699329120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 828744801116946454) (lf 8389533805) (lf 8389533805)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 126454441230366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1035953266674679908) (lf 5436416071) (lf 5436416071)) (node (lf 16980517101) (lf 8117423158830949711894) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 11678031918) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 1022413883442593828) (lf 16175079633) (lf 16175079633)) (node (lf 1108019663920054450) (lf 120958090969136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83572884127876) (lf 1106040) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973740181) (lf 125351037141046) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 8117206980551277395980) (lf 123159866687688) (lf 123159866687688)) (lf 3416479)) (node (node (lf 34636696838159) (lf 98964099989532) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570745373) (lf 131955757547606) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644037) (lf 104463134605326) (lf 134705812644037) (lf 134705812644037)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 1008893186003435550) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 7969822190140798730272) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 1035926879268028468) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 1080959576134516782) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369477) (lf 1022425978875985968) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 12348801080) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191810515078) (lf 8053751815) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930803) (lf 139646433427510) (lf 34638441930803) (lf 34638441930803)) (node (lf 16980386013) (lf 7674638245168773726220) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 1318945) (lf 15301640220) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 15436021862) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 720657310548230164) (lf 135805189808295) (lf 135805189808295)) (lf 3260741))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 94566053494828) (lf 3959775267) (lf 3959775267)) (node (lf 129757137731724) (lf 1022420479438716948) (lf 129757137731724) (lf 129757137731724)) (node (lf 62129454063665) (lf 8560280130087163756576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 138546787041287) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8855364995867386429492) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 15235219512) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 990896377935134782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 125352379449351) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 963872580610719802) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690018385) (lf 5903624714399380570126) (lf 53332690018385) (lf 53332690018385)) (lf 3359007)) (node (node (lf 123156108132496) (lf 1026943867054456860) (lf 123156108132496) (lf 123156108132496)) (node (lf 4765294659) (lf 9298194954321929224270) (lf 4765294659) (lf 4765294659)) (node (lf 108807456308923179341512744) (lf 8117423157731438084116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342673))) (node (node (node (lf 1187975) (lf 10604290078) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 810743596075876398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 15234940950) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 103365233573926) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 13825515598) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1135009369000722486) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 124808529166416) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104597278908) (lf 120960238452816) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 51129505521685) (lf 1026907583170199580) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819341499) (lf 126457662455886) (lf 12819341499) (lf 12819341499)) (node (lf 1013430876934635680) (lf 8117288046444081840142) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522861)) (node (node (lf 99517413499043) (lf 95668115193886) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 131949449314388) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 6936696430122569564182) (lf 614443) (lf 614443)) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 139648580960286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1135033558257041510) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 114359276273686) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 95666572001326) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 11677925422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 1022431475628900388) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131093) (lf 846777891324133432) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 16912539772) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1026938369496236086) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 6789068428839538032652) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178761)) (node (node (lf 10551960966121102950414) (lf 8053506076) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 139100906021037) (lf 125359358771296) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 972855591146553358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326265))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1026907584512950302) (lf 12416524455) (lf 12416524455)) (node (lf 14832771269) (lf 1022405085873045518) (lf 14832771269) (lf 14832771269)) (node (lf 16175194343) (lf 8560136014899087638560) (lf 16175194343) (lf 16175194343))) (node (node (lf 113811198828687) (lf 442373) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 102266661453876) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 124806381682736) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 891816086621175868) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 123157785346106) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701903) (lf 846753702068322316) (lf 69825498701903) (lf 69825498701903)) (lf 3178773)) (node (node (lf 53328528777233) (lf 16912449564) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672799) (lf 138554572243056) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076843046387410583718) (lf 8117306064141126238228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591))) (node (node (node (lf 1368199) (lf 8926167047) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 117659287601196) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 15234924564) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507192074417) (lf 6789149506826970382372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 927843786745823290) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1135006070466052148) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 15235252284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 114362363281476) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 1080990363332509798) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 8855401027962940342330) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555800609) (lf 5903633721598635327502) (lf 53332555800609) (lf 53332555800609)) (lf 3244321)) (node (node (lf 11208532131) (lf 1080989262411497500) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1026938369496236116) (lf 14161600707) (lf 14161600707)) (node (lf 1080992019110461608) (lf 891794096388620308) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490133))) (node (node (node (lf 1187973) (lf 86870478979102) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 963865983540707374) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416623758) (lf 1022418281220735008) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 679987) (lf 11140841510) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 14362001413) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 15033172022) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 124809066037336) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 120960775323736) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537050976269) (lf 94563637493788) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325099) (lf 139651802185806) (lf 12819325099) (lf 12819325099)) (node (lf 1013430876934635680) (lf 7305658328797149446158) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178801)) (node (node (lf 125905692598437) (lf 10603642910) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 8486529212276024311894) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 720658410059857942) (lf 1941675) (lf 1941675)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 927828392710619166) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022399588180606988) (lf 7047159881) (lf 7047159881)) (node (lf 1941677) (lf 10067099670) (lf 1941677) (lf 1941677))) (node (node (lf 11611021453) (lf 98964972421172) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 8486430111093989425198) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933443) (lf 1022418281623388198) (lf 5704933443) (lf 5704933443)) (node (lf 8389566517) (lf 104465953177656) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 963883579015348302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 1144031961552699446) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 5903633720499123699724) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 12819112095) (lf 102260219002908) (lf 12819112095) (lf 12819112095)) (node (lf 138551150198956) (lf 138553498501216) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 9530228750) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1134993975838441502) (lf 15637749925) (lf 15637749925)) (node (lf 14832771213) (lf 15234875406) (lf 14832771213) (lf 14832771213)) (node (lf 17114718439) (lf 104464342564896) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581174406) (lf 113258623778870) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 117659824472116) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 882806688678707256) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 972880879913992252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 12483231802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641437727) (lf 104463000387596) (lf 52232641437727) (lf 52232641437727)) (lf 3293461)) (node (node (lf 10625756950164884652048) (lf 126450682986524) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866527) (lf 139654889193596) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 6936804515414115024916) (lf 66528037642343) (lf 66528037642343)) (lf 3342663))) (node (node (node (lf 335879) (lf 98965106622492) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 11543707692) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 1022413882503069718) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367919587536) (lf 118758262374436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940559) (lf 102263641767994) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 1026919679140855860) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 114362497499206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550660235) (lf 1144046255808168048) (lf 12550660235) (lf 12550660235)) (node (lf 12416516248) (lf 8855464078357723643962) (lf 12416516248) (lf 12416516248)) (node (lf 12986944728738600517664) (lf 7969669057857863204878) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195173)) (node (node (lf 12013854883) (lf 1144040757645852700) (lf 12013854883) (lf 12013854883)) (node (lf 11953868501719538221060) (lf 1144031961552699476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080992018976014504) (lf 972858889681436692) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473751))) (node (node (node (lf 1253521) (lf 1144001175697211422) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 102266258800686) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 1022425977802244128) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007251) (lf 101166881374256) (lf 2007251) (lf 2007251))) (node (node (lf 1466515) (lf 15033171975) (lf 1466515) (lf 1466515)) (node (lf 1482805) (lf 983094) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 14764761180) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457101795695841518534718) (lf 127558113624156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020239958036) (lf 963865983540641820) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 33539064504349) (lf 15435874388) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892579) (lf 6936804512115580141582) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 8412490009117514285188) (lf 86869472100382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 1144031961552978006) (lf 127008023109831) (lf 127008023109831)) (node (lf 130857723248810) (lf 7010591492808599076886) (lf 130857723248810) (lf 130857723248810)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 8486466131094915432478) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022413881831981068) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 96767761055776) (lf 7584211023) (lf 7584211023))) (node (node (lf 25840603750411) (lf 98964972666932) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 8855401021365870575662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 936849883871707192) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532435) (lf 123154228576340) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 1144039658134208566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718556701) (lf 7674566187574735667212) (lf 68725718556701) (lf 68725718556701)) (lf 3260685)) (node (node (lf 10671546511) (lf 13825064988) (lf 10671546511) (lf 10671546511)) (node (lf 34638576148527) (lf 15301804132) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 675621314274443284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 15906611341) (lf 1022413882368851988) (lf 15906611341) (lf 15906611341)) (node (lf 17114718383) (lf 114359947362336) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 131953475846196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400518164) (lf 972878682836893752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 12617236540) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 1026943867054456839) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 7896134307331279798330) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 118756651761676) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 123705863954577) (lf 1035945568885194780) (lf 123705863954577) (lf 123705863954577)) (node (lf 139650796044446) (lf 963883578008715342) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227497) (lf 101165002326036) (lf 62129454227497) (lf 62129454227497)) (lf 3178833))) (node (node (node (lf 598033) (lf 1105948) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 963864886311043116) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 972859989528608790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587985) (lf 1080966174210916410) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 102260219002934) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 1022435875957178438) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 13288325190) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1532043) (lf 10603446300) (lf 1532043) (lf 1532043)) (node (lf 11585104751533025091634) (lf 13825114190) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890961569) (lf 6936696425724523053070) (lf 123709890961569) (lf 123709890961569)) (lf 3227943)) (node (node (lf 55528894341157) (lf 139646433427484) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 1144037459110920276) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 120956211920916) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 1646745) (lf 1646745)) (node (lf 130304812916909) (lf 837765196256067630) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206735) (lf 1044959918857977888) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 8560181059691454447664) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 16107217008) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 963883575726948406) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 15571116136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114775742)) (node (node (lf 52229017165847) (lf 963869282075574300) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860061) (lf 17046683732) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 101164599672846) (lf 57731139018789) (lf 57731139018789)) (lf 3424567)) (node (node (lf 56628003282983) (lf 10603888670) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489772093574) (lf 1035951067651424352) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 101165136543766) (lf 8389501029) (lf 8389501029)) (lf 3539303))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 131951999451166) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 9298194966416557129828) (lf 5973286983) (lf 5973286983)) (node (lf 1974509) (lf 104463671476246) (lf 1974509) (lf 1974509))) (node (node (lf 1155211) (lf 11678048302) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 125356003328046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 1022418281489170468) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 11811930160) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 16912449541) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 126450682986550) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 78074720927756) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3482023)) (node (node (lf 52228882882575) (lf 1135006070465789980) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658617006051033448476) (lf 14362280022) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 128108474179749) (lf 107761669537806) (lf 128108474179749) (lf 128108474179749)) (lf 3227961))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9371954882630858309662) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 124803965763596) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 828750298675085344) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723245044590043142) (lf 1080962875541815348) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 837768490630168628) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369429) (lf 1022431476434206768) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 127555697705016) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 9060679764) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 113262180548666) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332690001999) (lf 96766418878476) (lf 53332690001999) (lf 53332690001999)) (lf 3260687)) (node (node (lf 53328528793629) (lf 15435874332) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 138553901154406) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394310) (lf 8560009907512451268628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293509))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 102266124582956) (lf 3959775243) (lf 3959775243)) (node (lf 129757137633420) (lf 1022425976996937748) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577312605488510992464) (lf 120957017227296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 139646903238710) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 1008905279020630068) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1022431477239513148) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 12751454270) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393365) (lf 1135032459349426276) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 102262635135034) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018337) (lf 8117234003248553295886) (lf 53332690018337) (lf 53332690018337)) (lf 3490079)) (node (node (lf 1008894837821472912) (lf 123153356161052) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 1080977168320561230) (lf 5033730115) (lf 5033730115)) (node (lf 108807751456828358694338600) (lf 855765299369590804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375445))) (node (node (node (lf 1253511) (lf 10603446279) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 11677384750) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855844044998) (lf 1022407286104293408) (lf 130855844044998) (lf 130855844044998)) (node (lf 974931) (lf 104464745218086) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 13825531982) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 13825065014) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104060407996) (lf 13959413840) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 33537319477261) (lf 1035914782559158300) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107379) (lf 131955220676686) (lf 12685107379) (lf 12685107379)) (node (lf 123709823844512) (lf 720654012013346830) (lf 123709823844512) (lf 123709823844512)) (lf 3408175)) (node (node (lf 125905692565667) (lf 8264925058224903012382) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1144052852273938516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 7010483406417541988374) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 8265069173412979130398) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1135039055815180400) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 972859989193064470) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8855446076609906933904) (lf 1022435873675477028) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131061) (lf 103366441533496) (lf 8121131061) (lf 8121131061))) (node (node (lf 47832447049751) (lf 17046741118) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 1035945568885194806) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866572952) (lf 7010429357724455305228) (lf 123159866572952) (lf 123159866572952)) (lf 3211529)) (node (node (lf 10551960982613844549646) (lf 138546787041308) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 139100905971885) (lf 126458870415456) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 118756785979406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 1035914783767707678) (lf 15637749927) (lf 15637749927)) (node (lf 15906513093) (lf 1022413881966198798) (lf 15906513093) (lf 15906513093)) (node (lf 17114734831) (lf 103364830920736) (lf 17114734831) (lf 17114734831))) (node (node (lf 6420178585566483398790) (lf 1089590) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 8855274923874838855732) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076869) (lf 15235153968) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800663) (lf 108864268189756) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1026938369496236039) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 125356808634426) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332689936415) (lf 103363488743436) (lf 53332689936415) (lf 53332689936415)) (lf 3195157)) (node (node (lf 10625473221738958618640) (lf 17046683676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216607263) (lf 139654083887216) (lf 69823216607263) (lf 69823216607263)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 1630343) (lf 8926461959) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 1022405086409916438) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 96768029491236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956877) (lf 927843783054671879) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 9298122882434240004148) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 12617474108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 118760409858116) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 12416614568) (lf 963872582892437562) (lf 12416614568) (lf 12416614568)) (node (lf 53332555735073) (lf 6789077437138304417806) (lf 53332555735073) (lf 53332555735073)) (lf 3277089)) (node (node (lf 11476967587) (lf 125352379449372) (lf 11476967587) (lf 11476967587)) (node (lf 1017928977795809475) (lf 1035945568885194836) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 8855486620552901755048) (lf 108861583835156) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))) (node (node (node (lf 1253509) (lf 963857190736281630) (lf 1253509) (lf 1253509)) (node (lf 103915460059301) (lf 95665565122606) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855776862350) (lf 1022420480244023328) (lf 130855776862350) (lf 130855776862350)) (node (lf 111830139851395718072385586) (lf 127554489745446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 14362001415) (lf 1237139) (lf 1237139)) (node (lf 12148170899) (lf 15301640246) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1044959922616074328) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 14496284760) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51129237020685) (lf 810743593928343580) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221098) (lf 14362001492) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 827491) (lf 91268994875406) (lf 827491) (lf 827491)) (lf 3211569)) (node (node (lf 125906229469349) (lf 927828389891850270) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151171) (lf 1026938370838528086) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 87970996813846) (lf 1958115) (lf 1958115)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 9298086841542593069086) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 12080021509) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 927837188803641390) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 1022424878693253158) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 7969885253729721565240) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546408279848181766) (lf 1026933971449659399) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 123153356161078) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057749) (lf 6493974566855176880140) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 88521357582479) (lf 1008908577555300380) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135011022429913260) (lf 139653010145376) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 127552879132686) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1144001175227400222) (lf 12416589993) (lf 12416589993)) (node (lf 15906513037) (lf 1022399588717477908) (lf 15906513037) (lf 15906513037)) (node (lf 16040911055) (lf 107762877497376) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574514024582) (lf 8926167094) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746023) (lf 123157382692916) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 1022424879901212728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 118759872987196) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 117655797940231) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364418591) (lf 108861046964236) (lf 69825364418591) (lf 69825364418591)) (lf 3162391)) (node (node (lf 10625756950164884619280) (lf 131948912214044) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551768223) (lf 963883575726997582) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243913) (lf 7010591491709087449108) (lf 62129454243913) (lf 62129454243913)) (lf 3162443))) (node (node (node (lf 598023) (lf 8925921308) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 138550008840236) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022418280549646358) (lf 52232104501263) (lf 52232104501263)) (node (lf 1085498367919587504) (lf 127554355527716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 963872583899070522) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 9298239976024551850036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 1022431477776384068) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 972886377472131142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302667) (lf 139646903238776) (lf 1302667) (lf 1302667)) (node (lf 101716906541208) (lf 1080966173204283450) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944728738600452128) (lf 82472901722126) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227941)) (node (node (lf 12013887651) (lf 131949449314332) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 1080987063388209236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909421) (lf 118757188632596) (lf 909421) (lf 909421)) (lf 3178841))) (node (node (node (lf 1384593) (lf 1144001175831429150) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 7600896323561772761134) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1022431475360464928) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 103365904662576) (lf 2007219) (lf 2007219))) (node (node (lf 1728659) (lf 15033491552) (lf 1728659) (lf 1728659)) (node (lf 33538930286629) (lf 16912449590) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769429) (lf 127558583386206) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388927) (lf 15570108510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 1026916379263352860) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 16107044948) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 7010591488410552565774) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 102265185058846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 8486529217773582450784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 7305739397988488773654) (lf 1941613) (lf 1941613)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 8855401012569777553438) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022418279878557708) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 6936804522011184791584) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863667727) (lf 98961684070407) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 963865985822670894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728707) (lf 15235072038) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 114361557975096) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 125353251864660) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002839869819446395028) (lf 126451891093558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843421) (lf 720652912501719052) (lf 1843421) (lf 1843421)) (lf 3293453)) (node (node (lf 12819095703) (lf 688156) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 138553766936676) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777095) (lf 82473304375316) (lf 131407277777095) (lf 131407277777095)) (lf 3178821))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 8412499018511429255212) (lf 3154485291) (lf 3154485291)) (node (lf 129757137731780) (lf 828743701940862996) (lf 129757137731780) (lf 129757137731780)) (node (lf 16040714415) (lf 972865486751203360) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 126452763508790) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 12080578612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 1022438074040942648) (lf 1761367) (lf 1761367)) (node (lf 139654554501334) (lf 127555966140476) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10805780631) (lf 123153356161031) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 8412643141396086767674) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690051161) (lf 120955675049996) (lf 53332690051161) (lf 53332690051161)) (lf 3293463)) (node (node (lf 88521290481808) (lf 1080981565829988380) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 9298122896727891165262) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 846758100114833428) (lf 66527500738633) (lf 66527500738633)) (lf 3211601))) (node (node (node (lf 598041) (lf 783713205641134110) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 1008900882584829996) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 1022435872735952918) (lf 131405666967751) (lf 131405666967751)) (node (lf 1085497268139327664) (lf 7231952430489609371686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027071633) (lf 102263507845178) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026295952) (lf 963872580610506806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 124807858077766) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 127556637229126) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102265185779850) (lf 927828389891653660) (lf 102265185779850) (lf 102265185779850)) (node (lf 11585104751533025091626) (lf 117661569302606) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123709890896033) (lf 7010483402019495477262) (lf 123709890896033) (lf 123709890896033)) (lf 3260711)) (node (node (lf 88253503491431971867082756) (lf 1144052852273938460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 1035953265466703956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909411) (lf 9932881940) (lf 909411) (lf 909411)) (lf 3342681))) (node (node (node (lf 1646761) (lf 95666437537838) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 113261375242286) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 10738229280) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 108863462883376) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1026933971449659446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048106303450790821912) (lf 5460875833932270125068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17114710206)) (node (node (lf 34636831121423) (lf 1026919677798285340) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 123159664394326) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 846754801579950094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473719)) (node (node (lf 56628540203047) (lf 117658348077086) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1080987063925211232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 846759199626461206) (lf 7315693613) (lf 7315693613)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p26258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d42d645ab8aea16aa2d4c5750b51169e2ba85a683e700f40f941f7807a07da0fcc03d03f10f7e01f83de9e031b2c780458f8ae6163a2c9c5730b25348e304900e8e0701347c6426184c2097469140158e060052814c0af011617d2813cbad151e0b1c52b42578be6095c12a8685093b126c24e802ca04b18842cd50238092013415e50218bfe07741324e31809e138a6e8c5790be607dc1454dc59b0a0a5c7334d319a6237140b08e309b9b05340e44da38c6211aa68dcd1b1b4605bc7184d499ba235242278dcca03f069c4d6501d8c6211fc32d470b8d961c2a80dc5710c4a1ad480d501984863f0e1d2901890633f0c418501b83fe166a80cc6290f731b2c3dc50178d2217f436ac6cb0da91d8e4088762a02b394c6e182fb1d1d11b6318848108d91b5e36586d686a3090c1a8501384d617d27b4c1fb058a0a723dcc6d50ddf3da4377478f90221ee2385c70b0f1d134e2698684a0231b3c121839d06b5403e01c803d05aa0924145500d8be2196a40bc8250922205a791cf230cdd402e10a8c9c8df718bc37d4e4d807a00fc7268e610afa397a804c62d0b511fce40887f2a00f27dc1d68ad8a00b18842cc4711903a1c4403147518f8a06c43cd87509fdb3fb40314ff180c63fc40ef500389b2068a800c7d70e6f20ac39b48159066205433742d180c61c4440e877105a13ffe3ec872f905a1cba0dcc74d03711ca63ba87e30e513ff607281129ff7050c08f4ff98f0e1dc2246c48d01011df6412877c9fef209440bc8170cdd1de641987788fb720743ed472190561c827fac7fb0f291c6641687189fe7053406e80809fe31d54387471380c61c4c3ee4fed9fda1c427f7c7db1fdb20743e0494b85ea0d32161c04905851d5e40e8756929325244a580809fd703540404fe9829e02027f3c27b07293f965cf860114a13f8e120837b06bd3f8616a8633057d0f3624c83cd07ed3f7e10e81de9fbb18ec7edc7011fb319ec2894fd7849600b27eac51b034e155a7c7c63d1f1d3f4e35c86350df53f4636783a10fd93ef635b8fbc9f9f03740e347d3904a1f4a3ddc7ef0f753f3607080808f2f1e743cb47fb90221fea7b7c6cf07423dba41ec6cf05d20e7c1ad46ef907a1e3c36686ef0cd20d6a7e5cf17105d3f2603f82e09f8f1b8c33b836e9f8b3e1c2fa4fc390661fa27e0c6ad0c421bb27dfc0d301613ef608783369f770f942cc4fb9884602027dbc4710b5e19527dac74f1f671c4c0314787903a1e1a7d8c09f1b291e2e3f1878a9f5f0ecc37f4fad8b4617427d5c6070ca9201630d86ec8bcf20142f34fa98c5e1be27d3c6750a253e9635d86f89f47127c0164acb8d262b2a382c70510613e86304848508891c2e385882f0da93e7e12985f49f3b02b42354f9b86de19f438046f38d9a1bca7ccc62f0dfd3e5e3188f548fdb1ac437847098e121fb2284c0ef0249141627784cc89d3141403e850885bb0ed438042d985ba01dc16c44e389d219ec2714f958c521b3435883ab0ddd3e4e36686d30e0e3e4636686ad0c421bba2cec5710b393e3e1d986fa9f1b15d42bc820a90071c2c40185e69eb318247ac828905aa082a7c5c5b10b353e263fc88429f0f15dc2bc802c9f0b1abc29986ec9f0714947c0c6110dcd3dfe3248f7d906220cc4054f7b838a20227bcc6151ea93dde30d8f758d9a1bba7b9ce351a6b37240b08d348f23094c15f47678ae6183c7aa47079ed220f222ac5710f221e5438287070ece1fdc402829f0b3a11542f347f9904a1fe27b8c23f058e0a727b2c6f51eca0a727b7c2e906b53db612182e906c53dae24984ca8ddb1b343764f69907e20ba3b4c8110ed13d9e3668243074a0a7c37a8f658ed220444224f63841218e41064f61809a082431c8f2c8e27201c38945a187920fe2154c04d0b420aa41054323807a08a40e681f686330c6433b83229ebf03740e44097807209ec04b40ed8e5e20b43a540eb81da03ac3424f5d85d60dba7a3c5a3083a3d1a7adc1cd03e93d66115822905110966158836d03a609627abc417083210fa7aac24d0be93d4e31b85f49e8709247a14001801a000425a83d49e8f01347a34f51809a08b40404f4f877218f41de4f4d84460d1a081c0e9028e040a7a5c2490c2a17d27a4c07900ee01947a3c20d00560fea7a2c14b037d3d0e31c82bc9e83013c20e80809e7f392c3228e3c9e7b15d435c86849e770a047984f399e623cde30a82889e6b0d940af4f3381ae06fa798c039012d1d5641687549e5b08a47964f2f8296071a796c04d039a0832795c04d0456083a001c00d0006000403183e70e1a1eae41587aa9e53182c34d86e29e4f3c9436d882f0e161e3c409835b0bc619ba792c5d90bba19bc1ad8f23902e20943c94f2181ce042278fc0750a0d3c7624984ef09953c6e31f846e9e33054c0ab802c9e2f20fc3c74f158d9a0ba435883631dfe1bba789cf070aa53c460f8828a9e1f1b341d2862904861bcc77f835e9e1b0bac190458b8ae6162a785c73b103a1c92784c1db058a0992783c1c50fcd3c161ed802c9e0712642894f018d2a18041c086d49df714c4366851b1df61c2c41786d70cc2198c378835d1dff210477ec8330f213bee366878f107a0d7433486f086a30b9c1ad434f86a201ec1a74ef985d20d820e2c83f1079070e0e180750389173603a807b05c1172e2e5807f0b99) (q (ReplayFast.packedGroup 6 0x34c16b510d870625aa885d0d7075a2bca884c1490215441e38386d8a20b13bc07d9103892612e2880c13f024543fe06880b4a1fb1cbc39c50fb8c521bd287cc0fb060143de1108fb2a1eb1a2436b50f3870a41263499048a1e313bc2aa50ef8e3a1cca876c07505bd43ae3148a8aa1d31a9486b4efb8c523bea873c6370d7a0fd42d3469783ba1a5c2c047ed875a1fb2871c3af21c543961bb8350a1c718a437950ab8d3a1b8a7cdd0ab1f361b8a870c6a71fed437e12482bea1bb09242fa50db83e20c8286cc1a71351413634f904ca1af1b4c38386f0a1ab1f2442050a98dfa1bfc33e90a8a1a71af434250d188fa421e31b9086a19f1834866c69f0b15432e042802ca193180436950c7821e431627884cca18713c425b50c1827a047a85fc1f10b1942f62b886b51fed42ee2d785a8a1730e0c34a86d6a16f09041bd883ca16b1c5c4174fb59f6a06ba859c07f00f6143a282c10f0d6e124c28250b185d20d725acc14302452b5e06b8442955f2abc56b837516b12abe1c1837d155d42be116820ea15b01dc03d81c09f3717a42f68f9aa15719c433b8701215317c41b74fc582ba056c1b68fc4a14f01e40e350a5834e38fa851c1c31c7d42860a5835490531c244144ff99ff20b4a84fc2eb0639383e70781791b190a0e14185f4a13b04fc08f4175870605d284dc1f10c1e164a84cc38b0dd1425e31f85f4904b0e9c4125095849a0dba849c2eb0d09424612983c09fdb3fb423c508f90821c14369508d8bfa1a44369508b849a3d72844c51f0ad1421e1fa8466a10b1a4c35784ef21071f9c2aa50818d7241fe31a86f88fd31e743e047e78fd21f9c38281c520fb1b4c2eb86eca0f716bc1f085a682eb03ec0ba5079813e361283bc5af20eb13b436150738e0e1b52838c6390b4d1f363e68838a0df0f241fb506d8daa41ae7e5835c8a4b149481f50698966377a833c1a71c911ea61ea87a900c54196305869b0dc1418e41686c320c31fbc40f50418c16410282fc089015d41763828820a0b708cc1aa505981de415e0a0811ea0ab1a2c2d986c4a0a71dd438a5051828e041a827c25306dd02de04480b6a09b07c418d4f279e4e3bda825c7a107a9412630086daa08f182c2c55045822a410e39b870ca0831a6c2c5503f8c221b827dfc0891f7d40f604480b0a07703bc0af503988fa119a81bc63d1f4940d631e86fea067184429186e0a05f090c81750318a42144a817c37d0db640b67e5835ea057035405a50298c221b8a812c63b1f4940162798eee9ffb037c0e04fe38a3e144a7efcd6902f6355a7ddc2390b9d3dc6077811e9edb1a3427b86c29ecf1c543ba82d29ecb08e42e94f598c761be279ac0d301693c9e75286c11ddd3c961e483fa9e2b13c436144558c56115277dc6cd1ec93be63658f269ba30124814483f8ae63742419c04d1eb1176e2ed8f24905b1acc7dd482b8c523d9a412c37d1df5208e1d08f14903b15c481243518d9e0d4240dc0431ff920662b8900490271b3c7f14811806a3f7a407c61f1ee1201e1ce8f6c8fdb1b343f647ff810e3cd21afc6cf06bd15fe2b7857e81fb00cc07e45998ae216620f0c03503c1078e01a81e283bf00d40ef43d7806e0f5a1eac03707a90f6601b83d8811f00c404740918062024208ac0430229044e0218112822f010c08b411180860442080c0330201028602080a0814b010405240a38082028a053c041014d080e0228202840b01141024201808a080207fc03301fd1fd63678ef887d3011c1f443eb808e0faa1f3c04707cd1bc636686f08b3715c42cd47c990661f223f8c8330fe11c5e41f87168fdf20fc3fa47cf907e1f3a3a2c83f0e891e9640387a48ebf201c3af471d900e1c723b9c8070ee51c9e40387268f87201c3e147b1900e1ec23d7c81d0ffd1e8e40e87a28ebb20743ae473b903a1cea398c81d0e611e7640e87ae8f031e743c047658f3a1d923e6c7ef0f991d1e3f787468e871fbc3a145e79022179a400c811101d1f9641288228ef720943bd47cb904a1f2a3cdc79b0fc91ea63cd87a88fc71e6c40047df8f361f7a3e2c79b0f891ed63cd87b48eeb1f8c3ba47618fc61d823acc7e30eb11e8641687a08f3320b43cc442b905610aa00ac82b00291f8641587e08eb720ac3ad466f903619ba3dbc8190cdd1c5e409866e88571edc21540638e2e018a38ac71500c51c3e38780628e1b1c340314f8b8c3215c47c5435b8d9e0d6a1b1c6cf06c50d76367835c86c31b3c1b046d38d961b4a36dc6cb0db51b6636586d88deb1b3437a45818ade16022c1c56f0b053fee0258ffa9f7f01247df50098aea402280ec47f1b45403e303901c879b013c1e64fe184923f827d7c63d1f5d0aa611582a89ec308a47b04f63809a3d8a04bc0d9012d168602785a08a13012c2844f858c4e3e127adc2291eb509660468258820700ec0814f47845e3d1a7c6c0871e750826026820884170134105420d809a0832108c04d04210fee02783fa87ff013c1ff43f9809e0fe21fbc04f07ed0ff602783fc841f013410741f5807a07d20ecc57903b10f3e2bb83ce821300ec084410580760412059c049016502de02480b69e4300ec790412180960482092c04b0249048e0258122816b012405a40af809202ba058c0490161041e01d8106823f012c08f410b8076042a2c6c5730b1916462b985908b5b) (ReplayFast.packedGroup 6 0xf7a1f6c0471b12015426c8d8f1b2a12fc02880451ade01fc1f6841d0832105c796820d1b2e362c6c38d6b004e15142be83d90966352c790918b0d3e15ac49e43d9800e014c02b84fd07b20c3e3d287dc80ab01146b780471b123d1c6cb80551b1e0c3c03e807f082e04846c380e71a9612cc49286c106aa35f2187c0551b1e011c6c480451ade3d1c6cb830f024204fc09e81411a9635f43608925126e12cc25884ef1b0e364c49f842d0ad50c3e028802901ce352c08f869f07be361c259892512421b042be8d7d061e35aa08fc051008a35bc8c28d7d0d82249445484b305f6361c6b5858907bd01560238d890286106c2854051808a35bc0238d89186a01440a184d90836048401491990b4a0fea028c0451ade0144116822f1afa363c2e38d9680a301446b480551afa04fc1aa405580a235a409f8d8f008a35bc0238d89186a015406f8d8b09ba137c8cc8d95023e15140de88f489bb04847a485a5233101560288d69027e01146b780471b1230d426e820d004e075402a812089bb363c0228d6f008e36240258c350b4616946cb91990d82048442783ed0101015626e84df0d0901466c780451ade011c6c48c3500aa137426f868503aa0144106822f045a365c6be85c78d82240a028c0471b12365461a84df2332137434284bf1b1e47840228d6f000a014402983f50b4642046cb85c70d8235f40a09185023e0bd4181830502ee36046a581b702c61d2c39780fc8b8f0144029805712b2140448c87db0a7203ca02acd8f008a35bc0238d8923ca16542d185a500aa365a079c74d036d015661a919923c201146b780471b120144029805700aa03cc6be86c1124a0484092807d027a05dc6a581b709661d346c387af0792171c2bd83de81e705048c2812105de03cc34251e59b1e01146b780471b123c946c38f2d1e8e35ac2c88d970afa248449784f11289478e073813d024147862a38d94a3bf07340f951dd81b23cc28edc2f104aa0dba8ecc593046a162a8ebc159023d475630a828ea3471a2c8d151d381b203842214ad781be2b5a783c4f70d4a3c1c2aa51d181a2417a328c6510c9e17d28e7c0dd1b9947363588f74a10f11fc84351cb8c0a47261c590aa8cbf41cc376465d8cbe17a432e51c78c0e121432a482d8ae220b216ec63b05b94716369905d0d85470e17286b70e2d47060878deca0c718742b885b520c546fe0a08122a37b1fbc41751bb80ea047a8dcc49909c13c360f28f0ca36f0fd435e84e083731c440dc51b58b721b0a7a9c5751ea541a676890691ddd46ce3cb88491ee946c611882d6a343468436151af8d8641842cc47798ef220828d6cf750bc20d6a8d5c77b0fca3fdc18084a70d8d46a63f2880ca34b1af42d34f7b8c5e3e92782c2e50e2d2a6630d86a50b723dec7ba4a3b88fa10fa446c5fb111a1a4451d86d2911b17ec4468a3b0db21b4c1be869314f1299633e831a911b17ec44683710db228ee28e8a80911b17ec8d285150a3a28ec36a86870d2a299454c888d1116056c0ae860d1e1a07c40f48f0523513c361758f0ca3530574223843f01b63cc251dc51d070a0e0c5328a8705d61a7c51d81f102b63c36786831b028e04128d2c5fb0db21b4c85c83850d0e19845318a390bf6186c1268f5d07363dd44228801234a16bc32482c5150e469e0f8860f051146968d281f1150d46968c38a868fe31fc44055135a26a210a8d1c5b90afd46863f888209ffb05347fe519f8a360df436c519d8d2a0ddc36a4f079e0e1bb285fc60f217d3dee7bd86468ffb145c34986d28f03406c0ff87fd0f020cda08cc0270042046424e519b87f63d4c1fb519981e603c43425197810a033c798866b015e465631f8f4a8e571ed43955193896646460728100a31f17a4221518d887a17d23a8c0cb0ea211da8c5c145020946262cb8202a30f183c2c65185828208b41a9475b8e6e1d6c088820102ee0a4c0574fb9829603447dc51838c0617428c0c69f0b2545fe3da8740959303e417d84b3063e2b228bec5511ddd45ee2e9917980f61432876c07b21d945de088800f040145d60a581c8a2e7190c8ad51718c7611aa8b7c14d22c645b603c81c8a2d718f41db86fea2d317a422251678a4e3bba8b2c4c91c21458e0a6850ca2c3191477b515f8b620f5a8aec0ef1ff5456e06e82df00f607228acc0d71b993dfe2fd8f7ea2af01fc16f46e98c261a743745155886e17d28a9c21f006a010c0968fb2a2a31fec3db4de7830e379a3acc0f50d091cd607280fe8e3f08a4104405f80be017403081df0eb21cd438f914f81fa0024047514d89b204828a5c4bf0a0d45260748104a1df43bc07f514787f21724247514587ee0fe435e84e4a2871d6439a51418106028c04887238e321c8a89fc0fd21fa044a052c083014919ae04280cf01611996332866b227b3dd489dceff06b544e611881f69eff3dfc36951378d26145c36b4fb9807e3ee289ac7e50d8944ce2eb8f74a2631c5c40f512f85d23be2896c66906b544ae05f80bd1c3544a60a3830b06ad449e06580c11ab144960a38320a247337464d859719dd446603b9118a24305041aa511f8c021a4c36a511da0ba1b5a3cdc79b0e81127624e84e49f131ab47c88f891031446e33e868309c9446603a83549e4b105c79251178fca210a88ac1cb03bd444e13b81f4a2230de44bd510f8556))) (q (ReplayFast.packedGroup 6 0x14e437a88450ed21e3c14f85e508b94a9e214850e9fd308dc7f452a5846209dc17052a389b60482950c411019a1c3294fc4250a1549262119248a53b0214335863f015d4a660ce9299253718fc82f5299833a40f294bc027024143360f990cd03e94a562288187014d4a4e11b90ed06a907de2c381f6a52315142288476a51f0364931528d81a6417a945c0df0391480625a9200a51317a42f882888ee71dcc3a7528781be3732942c0d501654a0e04685f4a503167c22f83f8a4ff0bb4016471f839a1c7a93ec63124f7181c2fa527982b600b2187c30f07a9322631e8c88a4ef0a8c0698dd0a4eb3df4325527388320fe2938c63d0df219e42fa42c1828a06fa079c0bd01e50aee16085f105752a5631d863d0c6a2a52937c8411dfa42c2936c4a10a251d1e22084450c1a13720c7c747031d49ae068903c8e8f1d1c42352698ce219f418e5267828a4522012c0250052057a932c0d724c7021c7984ee18d6613c48314ed78d12197a6c6cd8d1dc2113c76b522f88160f14226922e8e6b04a439a479da44a11343ce47dd9f661f74280526188d23c9431b846aa4bf032c0dc4349869248e4088475981ee1d6292ec16f010649722c4c07b0b11497605d8090a4b718342c6427184e217d20f0c01303c148f61e2923ca4b301ec03b81bea4af00dc2058fb2a4ab106c0405253883211841fb434d82960d32928c177037d493e7d9874f036149362ae8291829a143a143c2870bda0a42925c11522ff45fc1f55215829a4852924c5870ba1491e0c99196861f0c3c27e52458b460832921c14f06a9490620e83faa47f053c214850a81db03f407681aea44f1aec380479d8f821efc3ce8719244e48f620283e6a47708ec04052398f161cfa91bc191024548d604180bb014548ce20d83f6a46303bc090522f89920f9a916c2351e8121de073800690eb21dc43a8080a45718ec37f5229884a15842865227801a024279cc0871e714816074920483a307441794017802e006c04040eb81d60412912c405089a11da911c075244301e428747a980120242188c047078a1ea2182c107060a0c44342521f82fa2f3a828c47d09d10c2e1859050a43b0c2c081521b853602828efc22923bd0fa61e2859707d148660d0905ea42f033c79852158072035c040521388c617d2908c403078a0f9c1ea87a10f591c0631d8700a41f0edc10446e9871e1ba23d2c63b0f4a1bfa232c4650be90a8e15182af0be9483603d807d0b46174a905c7150f160d1a102c7610409482609a84b11fff03fc7ff84fca40f087c1968346a40b05240824f1f80f23c7a853c14d214e458a0f1c2150396078a901d0fd01fd48060b291ff836203b407f51fd806e10347d94cf799de151c67b51fb81123e1a803d00716722be41cf8a0ca00f401c1d083a713d9321e59683a115d931166228c8719620bf462051f9817a30ca5efc5b517bd479617c813301f9336609480e502212b562b98575173a2e6c569c5b517312b465688ad50b6a2b4a66bccd719b2102c673500ba3ca402c64851f7801e077a88ac2fd222947d60678085015d307e6588167183d47ce01e8039051d47c60108104a27315cc2bc9138a3df0524287516d80fa45b28f6c13d01ce04128f5c0dd028a0722644c3b70e0131166448c4505ee30ea644c2f905f63222892c34f224a0d528f2c2210436320a66bc413081e335a7f8c1cb1fe1453e0a39148984b030c0658c2497a71c44387871b0e5e453a5e6cbcd17a530868f28c2102c231128f2c16323c90c36186884ca3d308dc1aa51e7810a02ca8f2c167182547860a7841b0a1d461639e8112988f311c2638c36a29b249467e4a998bf22a620ccc13f033206fa5f1c14502152f865f085b117c54366089900109f942fe07481089f5b16c45d249cb8b6a16e44e54c3581763eca492cc3512493d2619e898897f7107c42a484d8ae615e44264bf997f22fdc2dc8bfa97f316cc2da8bf899db0cf45764c738afa31ca61ac575186a16d44d34bcf8256044a5e6c5730aea2f3c2d98bcc99bf19e433f84e4996f33f467986c11989318621485d0986b15cc2ba89d193a216cc4e649cfa1b2281a4acc5730af208d40fb49458ce640ca42ac5730aee0f7a429c85310aa020249fccf319d61544640493d865e313a2e3c03b0b8d24de6488c4b05f63302492c5730aea24864e789d70b62274a48cc5730aea260c4c085b112fd240e42088a99dfa0d7244fc5730aea01ac03485ce909f321c2be8cb68fb7055c3ed484d846607da3edc1531f0d1ebe66f8ced098e31823d2c1a108dd1c4e16a86568b8f03a40438f868b4b15cc2ba807d00f6173a2c4c07703910fb6070848e87b3186c3528f74862f1a7c85f4005808600146ab42bf8e2613f208fc7150f163d3202bc5e90bda0afa02ac2fb00a7041c6a5405183aa0bca003c1432299001602880471b12015426c8d8f07da0c5c6a580051b0e0f2426e869f0b0a047c6cb4005862e352c1f680471b12015426c8d8f1b2a12fc0228d6f09662134002889f000e0f642bd83231ad60bec8c28d7c800f012c2a385451ad2362c09f80df01023d441148d7d05f635aa002c4b3000e0014029805705ea040439987a507a90c5e1f680471b12015426c8d8f00a201146b78f21062e0c4434f8d6b1afa13746c385891b2e08bc7d645898d8215f44a244dd8792) (q (ReplayFast.packedGroup 6 0x2e342fd8371049a1d9c18b91a70c9a2e429bfc51d21714dde28e9376a6fb18241455133a2661b4a27cc4e916fe13c476143458d1a13e41a286c6a6f7189c29c86ec903b16cc40e5077a1ce41dc8db53798b661a5a7e1c37b048218047e1411f8446047a9bbc37d0dad41ee35484f109261f4c3f284cb20f63c5288fc37b223d467617390b523394dd635d8c8926e11e6e3cd853aa6e71aec3425371a69a3d3c7d2536f8c0a1b82409cfcb10254db624c819f09c94dae2e490e6a6d3035c8ba53678aea3e7a337c6cd0cdd4d96056901ca6c718a47ba41038206375a9b0c5b9234612bc361535f8f264d7a337c6650cde3fdc3cb935f908646b2332c5e30cc94d760d1935b811202ca9accd81030238ba7cfc6331f3d4d5e75b8eab0966370a7cbc6331f2d4d56210850ea6a71394271849b07f14d4611582d6a69f05740ad8f868eb34a0c3ac534d8d761bf28abc07922ad4d2e31e8f4aa693391c6ee81611a7d4d1e8d58834a68b1a748194cbd997a3c129a1cebd1b02061c70052cd88fe4b3232cc5c90cb14d0635c9008812b11fc04a533f88fe110a99ed04302251c061db8700a67744648ba51d5849a4752910cdcd029a488299cc38d2129071e0a681c6a60f4a9c2149306a66f0ecc8274f058d563c1299ac6350b4d4cce35491311e294376309894521b94cc635d8c88a65f00fc01e8592a65b1aec270532b8b5e439a97ec49325f9431624990c4a1c31b0c257857e9e1315c4870458d8c061964784858ca65313c4993cf150b17162c25b40af8c660f0204ac6310c0e119c80e84dd0886024c04a80ae9df30ba434984931df14c962be83d6a64718fc235458b8b5e0f442c5532188fa3e7277cc6b71df14c7e36184a523451d7e100875f0e794bc630c92f0a25f1aac897531b8d564c6a98ed073137d4c6e17291aaa6331a7c849459b8c3216d4353859aa62f183c2c753158c1a162a25dc033006e12ea989c5b50d4e1b12988c60d0b1d1d663ac815ea61f17fc2bf530d89321a1278ac68d1e294b8e34692e2a187124c861530b832a06fa984c63f08cd3c563548f14a60f01ec2ea5305a5863c62981c471087d36ee85f8dbaa6031da4400829d0c9242ee0fd90ba9f473f8c0ab81531f454afe17692bea5ff18d435c85a8a5fb13c425c52fb8c764bba8d5c68d23554afe12592bea5f315cc7a54207840e076297bc03d00720a1a97ac1fb0b51431635490c4a1b71a7c86d4e2183023882979c6bd201137fe03d807505ad379611b82d69ac737a40c38d629abb35746f281871c5537ae6b28deb030e390a6d2cd7f1bfe35460c08d509aff05f40bc8d7e9af735ec7138de3030e356a6bdcd7b1bf606046a74d1f9a3e05b46cc8da5030e351268fcd1f1a02061c68a508b8712422a96ac1ff25a94bc62da8648a5df11f423552ed9e8a01dc85052eb8b723032974c50b0ac94b9e8768e969a1b058c0b38d0c8fe317e42dc91a30fe21922972c5e9087d34c61d891be8f8b018c3e284769a3701e403e81be9a1f34c468d816502d2343a971c6a909e21b1a970c04f07e600b296fc07f0a154b7606d9262901311c422047ef8fde202274bc0dd037d37e67508df909923a5a96dc04b0092068a96cc07501654b5e7fd84eaa3b347642e9858aa5ab1a9c30c85b50b36418436252d386aa0c7a770c68d1dc14b463fd859ca59f181c318901d08ce485c26e84429f3b18fc7ce52cd8c0e407490b8444a597182432d52c98ed21dfa7b4c62d0cb23da48044a658ce22992963c5af0c9146fe1298f5c815702ac2344123a37e048c09e831ca58b18cc16a86090cae0a242d781db0b013f163038fc48b0317f43488580a587127c28952c1a24a0c6a95fc1e503b14af63038fe30cfe17d241ec6d51f9620f24b6c37d06f625b289ad13507b14aee2d9901a9f2f092430485f48deb18247cb418f8c5214e404f818f0de941ce24c8fe29f8f184c1268fc68ecb0e0411f82c71e0240843b2883a891b41cc7ba448b89161232872d19d1f96439295cc2e706ea0d725efc5b917bd4ade19e86ab0d89423e2fd908ea55f17ec957520182624802187c40d061d03ce0bf80f2a3ff04c48ff479d818e1e72188c40306210d260968348860b051c18250638d66418a8a3c419228d431e35b90c6a3671ac48d951d58d3e4752948c0752291481e2089290a39b04ac9034ed78d4a3b5a08cc06f0231430607390c0a2f710a48bd47818d6a1e02332c5df0cc920fe2f5883ea3270ba48e643e9881e0fa288ac2152229450605d91409f7308ec7dc5189825e464a888c21b23110dce1b99110a56b14c43f6510d8702443282ac6a720a94ace210850aa54b036495252a382864a8a924c235249107de11a81f6a50310749405229829a48a2922c22f24894ac635d8f8ea34717e48d1482d8c4620b2052c0bb014943ce28e90f2a22708c4889512b818244aa893c0cd224d2076356881c903704a440d48198d5a2062403c6cf100d4a76067929ca42f021490b40058082001226ec41709b9479e06791e690ab108442a509b8d3e426a837c41720dd3d860e68f608b43105c2d04f5b807a3d6a8d9c3a123663dba8e6c24107420d6a6bdc17902fa35ea847d08f239949fe177927ea55f41cc8e64db582c236d28eac1f1213610e48ea4fff826a3ffa956c38f21554aae2eb85dd22794aa604f862b075e) (ReplayFast.packedGroup 6 0xd641ca46df92064ebc346837107421aac174866f227a4d7c24884930fca40c427c84f70d8616bc562838f0a261b7c9b391b3048228e431f9382a6cf186c310936717092b161b882e90d56240c332913d272243745314903a68a4ebc1b883a10d560ba4332890315894e0e17491b3270608f412089e10bea21e443d87daa75f4d141b886ab05d244f43328a63272225147cb53958d1a1aac17486cf0ef63fdc249939393424b1455a539186b20e429b8c3f509d54d9e8738ba2a65314b42398552958b0f647ba862715894bf63558f6ea58b1a3417493ae9edf0ba41d092ab0daa3dbc9db502d8a3e40b294fc2490579469e13c814f0acd09e62b3929f0ad109a613482790be945462b89151203540b6242856887b718341ed802c9b07126435e93b12722138262ec09f0a72360a1edc3db087d2e3e27c8aec971b1a349944a4f86fa40b49bb464d8a3a40ba27cca4f09f20d943264b6182c64bf2326cf810c9923ce12682d68c9b19345cb8b95149e13e41d98a850d1a268c28e88f3172217ec36988370ff6334c8408b8e91e713e452788f711e618bc7e2464d972a293c35584f907361a344d1851d1b6e2e443038b61108621043bd87052732193455b4b61a7263e445429367171d293e4d18b6106e2293c59682e90d9e13e41cd8b8d076e2a148408243171e0d6c2b88795275a1fec5bf8cd31ef62e425b0cf8116c12e365b08a4f165a0ba427c839b26e22e343c9939506c6184c8d347cf8fca1a342b787ce971b280417486cf0d561a342748b7f092613c40878ff70a1231725b0cb95165a13e41cd868d13460df49bb882f1e2e42c2527cb2d09f22e5c1dd8a4f16c22e3434d903296c30ba427c839b20922e443028fa6949f2e5c17486ab09f20e6c3468b95197a293c12492c5171a15cc307909716c2189c9db837d13454ede955848ca58b0ba41cd8cbd149e17f49628371202e12347b7c82f0bc23c5c7b752c587364b1428e89a2a58b09246db908d172220dc3f992c4a76b167c27540f981f20c629ccc68d27314ece12192a0a1bb18fc86e47cf8f9e3fda9d8c57521a5469631c91a49f4f148c370cfa70dc14ebe19e80fb06ea0c029d6c2e90d561a342498ff70f26201a7d8c0b71f614d863469360a73b00749ce40f181e204929d5c6090cad4a8689a835aa16f0dec85b91359f961b6a409c62d102500562d78015226a1b0c323864906820cfc95053a9908633c47fb53a78bf61b2c34686d3273620dc41a87f30fca1f3a9d2c61b255d4bd631a86b925e94e8e3bd82fea7431a7c99352fd8d1a4bf29cfc5fb0da54e760338106a73715bc85a908ca7330cf4172838321f14e5e1f783cea7270eac9b1532789e21a34993539185da0fcc78c50d38932434a7c0c5231f01199619e83a105d21a94367935f0cca4c6a9c7c3792325412682483d8a63f07fc3c9877d06694b46013815ea39316d435587f90fca166c19586c4a347050c95341b589324e3a0d9c1b300b206d27cdc5711f351f5696887d4a3431af424c84eb09c2169c08d92a69feb14746db4f9b8b6a4cca77cc5b5100e3fd480d4e038a3a0df477c48138c06204a6dbc61b211d1f3e34685b9263d12a625487ce997b09041bd911f1f960d6a3e7c5b92342468a27ccaed09f236dc3e78b97075a4e423e7c7cf09f2268c3db8ab701f62bb4172833d069e1a347cd8fd3269a0dc45c784e916fe0c042b8849309e232f43bb4db78f9e13e44d187b7156e03ec576833d069e42fc6db47b787163d742f691c889f31f3c5768b2d05d21edc5cb83a109f22e441ec9049171a182c79483712726268a27ccb2d15da1edc5cb83a11c0613e2855c5231e05380e3db8b971c064e5c3e78605165a2bb41d086ab1eea268c8559392a72f18a43108627150a2e3c5b080ad07ea3c6a855c37106ea42aa9c9c8411dfa210c3bd8aed05d21a348c98a4f255a4e5a701cb2d15da1edc5cb83a105d21aac5008e030a6e14e45bf8b6109324e3c4d181c3171e18849c95397956e0cf487c5395a1624ae41b890aba1562ada9c9ce35270605f40b18e0723da37229c7c6bd07ea46dc8ae84ea9c072bb459687b7172e0e847634d358bc20d8a3dbcb2d1c061edc9a68b7e8f6f3f4c5c7857115da0ba436786ab0d1a124c3db87fb1a69380e596937109d22dfc278938e9bd308bc1074d359f3245ac5c88a8519a707fc2cd47cf95da1f3c5cb8de91c06056450083ad19a6268c0e18e3502fa06047038d8523da465c69a4e039bd2380c9c8c1591401380e5ca8aed0f9e2e5c6f4868d075a1fb442087050c9a2adc1a7833d1d2937a63e78b9715da1aac3468b2d05d20e845ca89a306fa4aac83647cfa7222cb49a68b7f09e213a45ca8aed02b2280408787cf0a12380c0e181831bd11f3e0ac8a0109262bb486387cf103e1f443828aed0d1a1934971833d156d4e4657682e9269a2dfc2498b950d961a347e98b8f217a20d49bb89a2a71f2dfc5768a01021e0e7c2848e02a71b1a9440252cf88fe4b3a999c68d09264cca9c5ceff07b14e262ba85cb19f94e1e85f8dc2a653124c99453278e2e1f1c40f9326a70b0b9c352913d874a18a4121913ca7070e9c4818f74a7031f0c3c451a78482293a824c5b90ade1a94366868d108a210c3f987e5263e3fda409c5c90cad1d9e1bd8813209119364d1851d21e6423436986d7149e)))) (q (q (ReplayFast.packedGroup 6 0x16bc5d68ba30c2215d431a86b90b52148c7ed85f50dd20962244c2e90d1a1b3c35587170f8e183c7fb87930eee182c25b83d1102a208436185af10462e249c9869d208e2e041b985b3170a2e0c31786050d723f4c80486550cae199424482a526a1182e41184f113422e249c98665149a0de42efc903092e27fc267d16b15051256301849483df1a3435582e90d9e2054410860b0bbd07a634f860f0d7218d434686ab05d21b3c40a871726661f443e385af096e4cd42d483d107c2164426781e903de043c7e9920f1415183e41180150c1e124c5c5460fa18e41ac30786070d1a005435582e90d9e26bc3bc8ac321a62ed49cd9377158a2e82869c01520d626bc3bc93451585431e4118015171541ae411801509e22e2a34dc52b218d125634f84948c171a6c305849589ee1a3440a8494a0c31a6c824c60b264d1fd61be87f49df3011c02184ce958b20d434f87cb0fca2e32307c8230d1a005435582e90d9e2e2c5d7849309e20dcc5d0860f09d233c47fb88150e2e20d441087c725c612dc19e83d11586426c34f8a59264e447c3058bb48c1f005436782e90d561a345d78823171613c4249837317420d644d7877915861a7c5628bb506fa4ddc41a87cb0fca3fdc5c68ccb0c1e0e52562c6cf0d1a2ebc5c584f109260dcc5d0852120c92a6628a8f0290472a647bd8822912f225c8464823953242045628a990d761a34174835920e613e437e93750736208c1be906b26ed208e4d489a7104625c2562cac515320d649ba908121562eb45478ef9174d4046038803d007601bc1aa8318958b3dec54ccf29158a3ca48558a990d1a005435582e90d9e2ed41be9377106e20d441787f30fca3c5c24b8a912022296412087f4a02318cc346860905aa4be432b8ba10b5e17f49cd86c3094a15fa7dbc5c90b1d3ca600a89ae958b146456241b58c6e06d244bc5b3112d360e0568f1a97b717e42dc884923521eea54cc01506b226bc54c8a0d077a0e7c83984f90386069c71a4a99802a26bc5d78911121e1a3435582e921562ed428e837d26ee17ec9d38835105e2e843bd87e51e2e15cc962849715862a4434f8a99175247248364ac5a0e62e3a54ccd8321a613b417782ed0d86055c97085af2349241e7e5849692070ba41cf835c8ef31a34355833d258a1de436347bb8c3a11cc323476b89ee20d441c87e50e123db47db855288b718d42d4933503f60f8414f845b0f761daa254c68d09520dca44bd05d1ed920b684691bd2575208e35585b519a61b9e8308f6c8c270cf453145df8d561b1c19e8abd10922ae22c5c5b522a1160e355833d06ee4474363449785d2404224ac71710421f1c2c58f6c86e715bc898884886b72e842dc8bae866f039489f424784860d6a0d6c6bd26e100560d680151f0106b619b868d035a0e843558f750bae17841748247153214542ef4247866e1a340d683a10d563dd42f085df0a3e0e8435581ad1eea189c5b58f91174e185c41681b5848e06d219bc99f12062dea0d6c495035a1a7400a9028835b06b44208efd066e25ac2c18a40866f0dcc8c941ad892a005430981ad0d0e1b8a0d6c4950c264ab441184950c2600540d68b8f0a421b9a0d6c82305d21aac1d088430efa241c3f286cf1eda13dc2d786c706820cfc19e897b112e14645628ab90ade41242d985bf1fee4e5455e8abb092e124c97990e703f62ac419b8795035a069c99e4ac5892a00547944823892a184c4cf8583255a2aca2c1c3a10b051256562849510460df44b58ac5092a0ddc1be868910821c1442187e50d560ba4367897b133e44cc2d78317134a15bc2fe8ff70ffa124c5ed51339eda3c545edcb8f20e62682562d13310823bf442187e507421aac17486cf135a4e3c52b8b7b0d1a2b145cf856f20923fdc5d68493171241cc3048b7b0fca2e547b685af0b662e9c2ba862d25e634d432b927b0456092c1044ac596f61aac18b85af1eda3c545628bdaa2670e84560858313592f6e27c8bda905b2e244168b7a8e2718243198712a1b313dc2a94d358aea18e47a546598c5a196254cc6d3105e071478b8a9897af208440f8705038a44ca54ccd351ee90f661ec88430fca2a642a58848921704bc86c4907808a010c19b458390823bf495c41df83be160a481c37d0929208e1bd8494902f1b3c31482430bcd1b9634e86e48d1f1a3c95b45df87420ba436783631046144c3c985df102d212634591b4905b2e3c27b868d0d560ba436784bf0a52124c27493a91fa11e56313852d1e0d1b7e2858607090a108421f46658c264ab22c6c4f917ad091e1fa91a0802b091c00a837116f6125635586891edd0e3e2da882c848f091c1b882412366186c1c7801516ed0e3e24a8247802a0e3c00a82470d1e2aca24ac2470d161a1c355801506e2464c3cb88491fa21e543b182412366189c310861705d20e8495584950a522dcc5ba8b5d26d62dba24acb7316e22dd45ae85c9090216321c7c38f1495091e1b886ab07420ba433784910a46144a00ac6df06e21a3497e83a10d560ba4483890b0cde4d7c9558665092e12543f28ac1120644f45d6861b07b241248d98845173e091c1228801002a0c5a89ec3710d1a4bf436f86ab07420ba4481935f0fca44f4547863326ce13e427b86c30b5e182438953678dbe0dc434692fd0d560ba41d0866f09262b168398b889207) (q (ReplayFast.packedGroup 6 0x1ddc07d834f217e36ec61f8c430a323c145cb849320e62e2a229c3c11eb908fe11f89ae88474e8c41a435b88fe18c47d5423f902a0d6c52c823f175e17ec34486d3106a1dec3f2845317162df49cc84231e29114e344823f175e17ec3698b7d106a1f943bd835b14b208fc355939915861de47b6845286b708fc5d785fb0d121c5c59c83850daa20dc41a88010f961dec3f28b7d0a3a4e6456182eb06b6183434f8b8d171616745b6907327622e5c5d485b50f75167611f8baf0bf61a241c286d5106a1f943e5835b0c1a2df428e877b27322b0c34f8b8d171615cc41b87fb0e2e2ce42ce8a910b93094c84b459d8d12187c66982c717524cac7bf435b847e2ebc2fd8689070a1b5441a8b7d0fca1aac1ad8f151eda2e2c229d073172d108e3bc8ac2847f114c344871716721fd411f8a59090a108c319862d15222ea42ce928f0cba16bc80d87f70e0a43cc5be459d8a3e45a2211c607090a471c32d859d0c0e121432d91c704720bac7cf86730af215d42b981f50ba201f421191e908860c7c8f891dc8b3b08e42d78a59070a18043038a9105ae03642ce86db106e1fcc3fd901b1752474c2e483d1261e2e822cec5150889114e3fa8717167224444878452847f1fd4488890f0e2e2ce411f8a5908a7422c7e28159015d08fe38b8b39172e146c34486cb0d5618048648837105e20e43fd870910462db43b586170c6618b45488ba9047e07fc2b888030b3a114c22590d916f91dae5b68b970a361a24864860716fa1dac29781591419208e41a87e50c0e2e5c355847f0c6219542d78f6d16f9207e0ac83c08feb1a24365834f09522b0c1c187f5172e146c66186d7106a4c6c5be47f58fea205628e8b7c8feb1c5c59c86d10fea0e64254834f0a3e056465f8fa11f2e465c1e0827b152235e474882991ce11fd6561838309520d3c74747798b5e0c5c1ad4717802a040c5be44958c0e1252374c9070da917fe2ff93788dc315cc9c446cf8d264dda34bc40f2649199606092068cb3030494a411980ce0462307c6030cb1182e2b993188c0b181c99f45df8bfe1a5a1c6c38d1f8d162e0248fb88b070ce45644525a26a42c2290c2e9263e125a27cc5210dc217a47ec86f889770e6c7cc44ab8ce23ea2254c33d1585128e3088fa6892b121432d4489a42e3c9499f425988fe119a0f4c601216d040e12c81e90a2a208c34686ab05d21b3c24484f909d213dc28c851719e2040c2498717103e4b8c19e89870c221b82081c48909f213dc41184e919e207a428c82590d1a1aac17486cf12fa0cf43638ea310422054255810289130964411868d0d560ba436784a3092613c4244833d25c6208440a8cc319e2053c96f8352891309640f484890a3a25ea244c4a3091209640f486ab05d21b3c27885151582419455c856f09524ccc24a8abc894707a441184a30a3a2682251c259104612ec19e825903d2208c34686ab05d21b3c1a789a12726330c3bc877709461c5a25dcacf0a4a12de33a8fe2891309644118015135e2e2c56184f10ef109660f488230d1a0ba436782590a3a145c5c7848921023f8c248867b1f521be431e84b7134e3e6c4d444b78d560ba436789bd12ea162c98e448983d2096428e8f2884b307a428a848904b213e41b9c519135909661b981e90a2a122441182e90d9e42047f1867b1f5209645c444958b5e2b12244c69d207d0dce00a934517690d7637c8f4f0df909665d38f9b175907a612c81e90926183c411868d13424ddc1be882f1e2e177a191c71f24b5096612c84f909ee208c27481e909263bb42918b8884b3208c0f48493092240c45c441e984b207a4307868d0d560ba4367835d106a20bc7fb90bd1e2e178c2ec832309e2160c84087f513010d769bb86d706ee25ea12cc6ab05d207a4411835d09f213a427b8cf104b10d760f488230d1a1aac174853d04b2178c2b885d90da620d441787cb0fa61f9478b84bb19ea0c8c2788ef925c63c5467884b706820cfc2ae855b081e31fc67487f524bd0c8e34681e90da620bc78b860f10460c8c1be912f107a125c1cd8fd3143a45ac54d4323a10226f212cc68d0d9e4e6c7fb883526ee1b4c2fb89a1274226920f7c161228107a60f4860f104607bc27c84e909ee33c20f7c57119ea42042908ba683d3183c34686ab05d21b3c7fb88150e2e1e4c41087770c161b1c361833d0b5e12240f7835d03d213e419185b504b212549a28b9e86471b3c35582e90d1a1c5c3e384b707a20c8c374435d9582418455c41e983de1224174868d0d9e1aac38b860f1fee1e4c3bb860b102a208436185af03d22b1412c41e983de1224174868d0d9e1aac38b87c70c1e3fdc3c987770c1612dc1e8881510421b0c2d78f9b064607a45cf43238d3a411c8408b9884b32eb45cd869d209107a60f48ba683df122436786ab05d21a3440a88210c1e3fdc3c987170eee182c36185af0d8e0cf43e384b7104615ec1b985b30afa240c27c84e90dd2395412c81ef15760c8c9a042598c1e1b3c174868d0d563fdc3c987170eee182c40a88210d861f1c25b857d10461b1c19e8373120613a472a84890b6613e4374857b04b21a7433286051eb61b8c735837106560d72481c5af12062b1455e49038b5e240c562c62f238d240e5d6869d0a491ba636786ab05d21a3440a87d10d362e9c5058fd3076e4eb454742598b66) (ReplayFast.packedGroup 6 0x17e42ab87fd211a14744e34557831a115430d882f038a0e8c376445b874e27d222cc159163e263457186ef06fa0d8453782411a6a291222ac4b7031e1a7460785fd031a2ffc3fe882f038a11645e3862708aa1bb222ccbff031a1a74607818f0bfa1ff441781c51f822e8c0da84e917e213bc77744558d622c821d1c6b115e90d2e2d785b121ce3032199cb0104070e846db41e98c361bca0d4c831159106360c68b69176619c47ac418d88aa28240d481e916ae2ecc33a86711fc63e3c5ff89d7154a14bc0d3809f17ca12f433a8fe317fe145c0c78671211a20bc41c87450e122b242aa8bf109da063427241e9831e12f42fe81ab0a5e11cc5bc89ab0ffa20c47ea41ab8cea3f8c5c941a996f20e8c25e8bb30d0e19d433981a915e62a947f1934b17fe298428b81e883532de41d184bd176619d40d4862103560e7c17486750ce63f8c9a58cbd14bd06ae7f18b16835318740c785fd05ea1a1c297851708e61ff441b8835105e20e4400877d1e2e1c2432587bb0aae16f42d881ab03522bd43c7839f05d207a416787710f0e1d741a5836305d20e7c2f2824508b2080c0bc8332874712f45d986750b8a0e8c22d8fe317b10e8e33a84bd031e17f41d186870c9a26347f189c7100e1e5c41d87fc8b8b0e8c0c784bd0bfa1a1c2e28be48c433f8c550445b88e61874297818f0d3e19c404f83a3048618842d7845b17bd18862fe87bb10161c148cf89b88b8b19344eb44bd8d3a2ec222acbb3031e1a743388c891eb230fc37e908107362eac5d88a8d16d22cd45d28af50bf21b2c12186b503fe115440340ed826203b20c7c69f031e2e721c3c6b11edd0a76319927a831f063c34f8b72831f2e7c34f818f0c421a9425b8b8f0a2e13dc14e85fb0ffa20d441788390fca07143848975100a4ca42988a1102b21e540da8afe853b0a745cf84b7171e145c0c7869f0d0e19cc5cd862d070e432425e8a3f1ef225da25ecb9f096e2e3c1c385170d0e432434f867319e10e1e1c384bc8ab3089c27b85170aa6104c66144bd853a29ea1c3c6870c421a945cf84b7171e13dc41a87e50d8e3db411385170f96203441c8709105e07140c7869f173618b42ca867116362e34376855320f604dc31380cb082617143f18063122e06d4497429d8c421a945cf84b7171e13dc28b818f0d3e1a1c33886290f1a2f5c7ba8f6d108a210442385af0ed21c1438487fd0bba17dc2fd829d0a622e342a981a708e23da44e6429d973e188425b8b8f0c521a943c68f7510821c143fe85fb0bee177489b85170d0e4324423870910861f2c422876909ee2f5c3638f6d044e16bc0c7869f05ea19c41c381030d9e27347b4900908e207ec2ac829d026e032454c43878d0e2e7c28b880d044e16bc34f82f50ce21fdc7b4900908e207ec2ac829d053e04dc06482d300821dbc7b38799081e0e1c0b184bc8fef28ac0ac8b548f1b188431484b7171e13dc5cf85170d4a063c2ca82f50d0e0ebc1d283ab0fee2e3437687e7108621042a987e50e0a3db436387fd044e104c09b85fb0b8a0d1c3f1878c8fef18845cf84b7171e063c34f852d0a52286c41087050ffa17ec67487f6943712dc5c786210a5214b4352818f0d3e28440ac8ae09423284450d8b0d8d0e19d483b49a58bf61ff23fbca1b1422421c51547959696040c58646218c4242040c746218d3e2c720c7cb3f0c421fdc31486a50f2a2e3c5cf869f0d3a1a1c339851d0dde2cbc4d286d70da617ec7f28b9b211609341cd927d1eea2d8c42187cb02b241cc5018b8116c2063a4d2c82f038a3e5457746ef8c52090c1d2837d0dde1b3a3fbc7f70d3e2e823cac7f70d3e2e84310869f173e2e6431286a70f2a2cbc1d28f7510821c146bc47958d3e18845cc879507562bba3cacb9f0d0e13dc28b8c7f0d3e1a743398f93134a2e6c7f286f516c605643ca81a714052a667fc8f4c901b00cc01b84bc8fef18845cf869f0d0e19d45cc86a70c4a36ec2f4862f0c762e6c5b185b51dc22e043fb932d09da2a6463f47f78bf60f8426e85990fee1fe4382880d0da6191c28a93029b7719c437c4d798d9e2692661c5550aa604dc065920a997f181c7cf4b3f8d3e269257fcb3f02062bfa310c621150f12dc5c74a7b8d3e2a1a310c69f0c422a1a4bbca7b0d9e25da310ccbf0c42330a67ac707226d18863438b9f0a2e13dc63f86a70d3e19cc58e862116361bb44208705219233c65288f9717352c7611f8b1c963714b4298869f14062c6c0818ce982b22cba58dcb1b26ca2bfa661c69f173132fe34f8671150e2bbc0818f8f165d31fe35385fb0b6a4712621c5fb0b3646f436947898f120d1a5cfc69f0d3a2e7a61fc3b50df92f861d68ae28fe319243f8880d095e1f944244bdf97be2f82604c5b50b6230225d4c6a526c10636086818c971b145c34984f70d4a420a56fc63b08cd2b6e044903a959f106c1fd4ac98a5643c2562c08902bd0b461688223044a1b1254dc0dd05c12876213923a92fb36540bc8e1492eb14a4481c6af100920f635286ec9047208c2198251212d208e0568f1907de3c6a40acadb21ce2b7a22ec78f08b9200e10a8ff08feb1cec3ae91768ef3020c050476b84f64a3a36dce831b6612cc73d459d9c6e39042598da889531ccc080423f847e2ed47c0823f176a148c1b88b7d0e2e2ce41c58ac30d1a26bc25482e521f2))) (q (q (ReplayFast.packedGroup 6 0x3e54574437390821c141b943418cea0b4e7f18b7084cf3e247c883e1108613843f290748027004c0c6845b031e17f435286870ce6099c00a82d3211a435c41783ab038a4e345948b77197e2a02133c01315d1099613380c504c9004e0c6845b031e17f435282f50d0e004c1a0938d0dda189c25b8b8f08561ff428b8b8d106a1f9c2a987e501961b1c36181370b7e17041a3938108f10d060c7818d08b6210438285fd0cea1ff40fdcfe3171d004e33a8fe30026063422d86a5031e17f43438b8f08561ff428b8b8d03f620d441790d70fce154c3e587d30fca0714065880d1eda1b1c37685bf0b820d041968627218a23bc7f64013831a005422d86a50d0e063c1e385fd002612dc5c7842b0ffa145c5c681fb106a20bc3f385530f961f940e280cb101a3db436386ed0b7e17041a086271fda056459881b5119d116e34e8013031a056422ccb3708ab005457b442b89ee2e3a1ecc69d15ed0f1e2fe86a50b663f04422884310821fcc3f2870521c242321b9c1ab2119026e1f78466802706340098a8701350cce1be899e81371a745bd82d3013627f2169c675035714542894013802606ac169851b133d0b4e009809c835706ac009809b013b1a745bd409b831a1a940c786870bfa435c1d68ae8802706ac0c686a5031e0bd434384f701360274009864d171a1f9c41a81a70f961f944068f6d0d8e216c2ac4013831e063427b81fb0356027404d80130d3a19cc5798cbf131e29c40d386291e0d07ee352938d222e21220efcec502fe364204ec09b0a32145c34e898e813706ac0c7869d0fda2104382864d06e61a740c684f7031e1fb442087050c9a211c384901f0aa9004e0d5818d031e1a7400987ed002a2104382809b0c9a2cda04dc1ab031a004c3f688410e0a00540c7869d1692423428d8994802706ac0c7833310821c1422a8459211a405c28d8013132a146c0c686a5031e0e9c1ec867312e625b47cb89b6802706ac19988410e0a063c0c68459211a146c22a88430fca211422d80130b6626d2009c18d031e06ac199884510861f9422a845910821c1480b908d0a361a941d783d908b617042d785fd0fe615bc4ca837b102e26dc12183af031a1a940c782f50d0e19c431690090b4e07ec1f08efb10564aa404e809b05a61dc43b687570856004c1e381de88b7063c2fe87f3031a1a942b782f50d0e1b1436185810afe04ec27d821f132a205c1a383c720961e1222cc4550d3a2c2a22ac1ab0666211c38488410e0a210c0c7864d031a063c3f286a51eda17042df868709ee1b1c3e5869d05ea115440688c51985115628c898e866706343528fc10dda1bc49bd85d70c2e0e9c0c6867108aa2b7419988350ff9115634e8ae486672cc43f2907b1eda16bc40a41ab831a063c34e868713da1a9450589fd10c6219c2fe85170ffa13dc5c687e70aa620d441780cb0fca07147b688490d8e1bb42df85c10682189c7f6418d831e12f40d585251356146c846882f038a3c5c22a837d0666116c0d589ab097a149422a88250d0e063c2fe837d20320ccc4f4818d0d3e19cc29684d114290cce2ab868708aa12f40c785fd035626ac28d8525066642344178f17038a2c2458086270a5a1bb47e0866908b1155e3438455097a063c2fe81ab1356146c292833306fa40640c6936514dd115629281ab031a1a7c33a86730ce2155c298852d0a5217144fc88e111be2d0c5a7863108aa13ac93d92cf011a054c1f78fd68b8b05640d585250aae14c450445578aae17140ac8a088b8b17140d589ab097a149428d818f211a20bc0e2855713f2063457186b10dda189c9b28b428aaf12f40d58525031e26ac28d908d105e07143f68ae3097a06ac29289ab0a36063c846882f038a1fb4871818d0ce632fc537445b9fa2116c2ab45c5968e06ac25e818f0bfa14943fe882f038a171453e45258a4a2eca326c5fd0ff9188627791028bc30dec7b745c59f2a2b8a2abc6f30de2178489645258956063204ac095259d13467cb92ce88ab067480e434b8cea19c496b84e086670df41d0852484071f54268418d96f20d2c22a818d0d0e19d41018fe30a2614545d58557178614c450a815906662d0a2abc18d1756186c0c7834b08aa19d42898515211a20bc0e28fe30aae171435785371eea28940ac8b5307422c5a2e2c557031a2eac30d818f0696115433a85130a2a423441b88010ff61fcc7f182030bfa1a1c5f581b517fa16c47bf857f0c8e2064066923d0fd248922abc18d1756186c0c7834b08aa19d42898515211a20dc40087fb1fc617f434385310a52155c51081b5145e16c43568f931f163dfc3238819052a11c41f0930913d1155e22a818d0a52063c1a586750a261454846882f1e2e19cc0ac8557169e27043778a9f232a29749c78b128aaf19d40ac818d1756186c0c7834b0a26145484688371fc617f434381b50b8a155c8478b1e8b8b16c42e2461d8b6228ba2abcb3107422c7a101c18d08aa14e4296834b0cea080c7f18bfe840719d428985150d0e3f8c512815916a6080c58b434b88aa1a7433a834b1fc630021a5c18f0d3a303c2fc818d0a7a14c4294852d146a2fcc5e581b5069605646068b5b0b8a21142ab8f908b8b186c33a86710ff6200440c864707c211c423384eb08d202ac94c44558d3a11545d845bd8b963bda2abc3a11645115625b818f08aa) (ReplayFast.packedGroup 6 0x1636599858d140e1a6c295863b1f4a2e1234dcb910d3a3d622c6cb670d36281c2978af3175a13e42c6469b8d36281a35acf8700261a1424f8f0d00591a6e3348b6715e60ecc29a8b8511fe23f454586bb013e26a41b2836b02b6057405b8f87261a2eac0098abd069e0e0c19e8d748cd3199c9a686690d36281c29a8be90d3f1bf434ec67b1fc51a6e2978527143d19de579858d8b1a2eaa334d22b16cd199e0ac8b328cc3130c2638e148c5323a447580808c4711448a04617809e495214fcfbd25920a7a0d6c4990359133631484cc8bf30d3c74a45c58c7611ba2e0c41907f516fe16282ba8a431ad429045a9905e1b622acc70b06c1154e2ba85730ba113363dc84cd0cc644ea266cf750cc21ee225cc5fb0da912de35891ac8957004c38f8209045a0c6a1ecc23503e90ca60098321063a08cc850432387120bac86d914f2099091e043802c83f7004c01e803b063d076e0098071007a00ec03792d2836b27dc0c7c10313d9063635c8635064616a207ccfcb048d027630f85fb0da620dc3b482c7101e42ec7bf401383f612ac0c6809d01f206d4009818f0d3a19d43388fe31eb22e3c0ed86350652285c295907b0fd60f62194c6351fc62e3c326883520f614ac4f741db831a027400986751fc62e3c338869d036a3d6407c818f0d0e0bd40ed852b065203e40c6809d002619d47f18b8f0d3a063c33881b51eb2076c5e285b30aa626c2255c18d013a03e42788493036a004c0c7869d0d0e19d433884ab1fc63d645c781db0d361f44382864d096d12ae009867120fd0f6625c89b083f7063c0c6809d01f207ec17a8687150e149c19441fb802612ac0c6809d0cea07ec343818f031a027407c84f108921aa40da80130d3a19c42938bdb14660f6431a907b0fd6276425cc519034e2b2225bcba704ce2daa194c4930d5213c436585fd0c9a145c9cd8837106a20e43f987cb0fa61f943848341101a3be42668f1525c617041948cc2836b05640da43d99816099c5e441b580260f6431d818d01f2027433a8fe309e212fc5c784e922ce06d21eccdbb00250cce598810315e106d65738103164d03e6009818d031e027425b8b8f01f2193441a87e5085606d43558849097219c47d48332836b063c0c6809d096e03e40098b8f0972420457840f987b2063c0c6809d0ab212dc5c780f90d5616cc37392ba81f303e4009869d036a2e9a22dc24d07123cda18ac5b90b662e8a07cc67100263ea407c809d0b02063207cc45b0ab202740c6818f0d0e19d45c285b9062a0e247f180f8862b2bac5c28a4d0d560c522dec5bd15e516062c08b2a8ab3004c3388fa90ab20274009818d0ce216fc54e8b111f1e040c5a645bf9516004c3388f8f26e916f60818b328b03040c5754559813a004c0c6869d0ab22a3c2bf92b1171115fe59b810315ed15660c7818d013a16e42fc857f096e2e3c2ac864c8aff19d47f1818d031e16e404e80130ce22e3c32684b9106a2a543f28f6d0d563d647d28afc87a70114401434187a616fc2bf4333970a06d45d141db942e12e4509409d95d2076c594809d0682063c2fe868705d20ccc121839d0b02267a199c333002619c46448a808b030df428d92a08667076c594809d031e17f434382e913fa0e7c199906c8ab33df43dd44799f96405a169d0810b79099e35483e50c4611e20edc2670ab2027433a899f03b6146c1694267802619c47d48b7683b7063430f818f0b721a1c84682671efe20dc16287f314961604126838903b60a1c79c911925220c622acca81002619c47c7455787a214922a9c1a70a323c544148ac889731a9c28b889681f310ac5c785fd0ffa145c41b88350fe61f2c3f285811eda1b240ed8667067203e425c45258c0e121421fc51f087d13461be89ae88b339ec2be8e4e878f064c9354013802606341b9c23f15f10c562fe85b90c3e099c16387f084cf16e430f82c71efd06d631a8fa48027063433a801306e606d429881fa836b06d413386751fc619d4289851502b2063434e8459002606341b98b8f0a5210ac352818f0d0e19d42fe87fd112e20d43f286c3109216bc1ad8ba3035a2e12133c1b506e6004c0c686a5031e1a7434386730ce212dc5c7842b0a5a14a45b588e511ce2d7c2fe85170ffa225c41a8b650fca1b0c42485af16ce4bcc31685a707e649ec0e98f18840f0e941e341ada1ce46dc86891a3035906d643281b50736099c1b98013031a19dc33a89ed002a0eac26889f713ca413c129831502b6057410392e1069506d6292826706e6004c0c6869d0cea3f8c5c7852d0aa606d450b4553802619d428985150a4a3f8c0c68373171e14b413386a50d0e2f5c58689fa84cf099c292c3730026063433a84d193fe14a40fd426786e60634352818f0d3a19dc33a82670736282c26880150756279450289f7097a413c1b8901689a327cc268864d03f513462d988350fca3db40fd44bd906e20d43fd87e5103a0cac82a4267940a06340c785b30d4a1a1c33a867104cd11e62d991ae88b71a745c443c787562b621b9c013068214a4296853106e627f41e381590cea19cc46a8a7911a62cec22d8b44878f1a741e38b7a86e7004c1a085290a5a14c40c6801506e627c458186750ce62bec53588b9116e116e7ce88230a250dce0c68015031e1a7433a8b0b0d4a18a41b983a51ee90f1e0c7867506e6)) (q (ReplayFast.packedGroup 6 0x3c1024583829647a20e0c4e50ca606cc66f89d50aea23843d78b0e833713940d980e3185602ec042819b0ca6337c4ea8cb70f5e2c4a0cdc85311be07040cd8c65065e327a0cdc8531862066c48e41c190a6194c0a28cdf136227543ad87ed09c21a042b9867318be318c61b8c5118ae07042c147ed8fda205440c8c9d065e330240cc7af17992056270857310ca12cc2158c4b188e15f45f747ed99760cbc64d475b89c215cc2ba881510ca1fb4891875b19dd20563408673063e15cc2ba8b05160e2aac43389368fdb1384259842b188e2c4a272c1b301c630ac06280bb018e021405c8c7718b630cc653822b19321fb465c832f19c6316c33c867f09c91fb61158c9919c6316c33c867f1062334419884e599ca13942628aea836730ac06381b319d51d6e2be8b18836702e40718dcd0365070627083d10afa2064427832f18a106ce61580c5017602146168c6b14660214329822b117231f463a8049189e109405c84e107a219e433f85730aea31ec27584c917da24cc40a8fe9046226c40a4879481c730ac27083d10bd6038c0d9855b088d06ce0638cea81c719e433f84e5010a038c27083d10bd6111c2af8c8081c7038c61580bb018e02142f78c771866064c23380b92079038e61580bb018e13842ba857713aa490462d8c3319c6339c67284c5122e31242598bcc812f05140e0408580ba030c05e81b3010a30946088653045630a460d8a331846165c04b8c1509c228cc61183c5122e304c613817d099245fc40d4097818602140d98c250ca630a405e8c110456306c5198c230b2e025c02487ec812f13842b98575007a25042be8c18810b06cc0658a5d1456025c024822b198e326404285790ae6444c64685c71892445412d928e810b032c52e8579036615cc8898c8d145608ac64c81cb009200e40428f8701c602e43a9824718b61d6c4e38cd08eb7016402d80b906621d6a519c4611465297621a8a4b8cfe144a433c4e107a2219c2cb8818946715d42bb92728ca7109c329496d878a0f9a3afc75f022106ce06480cb1466329c0d98435195506ce0648a3312da012452f80cb194e292c52e81b294bf05942e38c3c94bb05f465641b39496012401c80851f0e038c656854303661d2439b8bcf097e13244ea8ca49497091c62a482184260894113822110423282426c4091f6520862f985730bd615e46428821109929167858cd8947f034c4e34a35882211dc7f784fc8ee71dcc1674a338192030c60e4a2f826e32ea381c2130e06402a515c0cb23f128465c78ac6923b325448e8cb2819f31c4633822b18d2072c0718085019e30e42f986810ce6313c198876b0eb631bc190836f0e5a1d4c17e911501fa0de4553495986262562270ccdb1456215433c85ef0cfe15cc26e84e108ce33846758cf319f6113450849db93b62e4a515cbfb19b5289632a914c866f04a419b486390c624d238ec71d011d194e2b985750ca63eea3fbccfd0fee33aa50dc067039128462618b5e93e7158494347af8f5e27cc26184c518b127ce66e84c918bd27c609f9236848f012c07782468e471c8c047481d88362072273c6790cfe012c02784e691030cc444049ef8092432a4f4c42523dd277e0a484250a19276e2b9857517f127660a2928a93af01ec8a449d58aea15dc2e049cd89fa10ac28042a7832a070a123c5790aee00e4123422b84560a9c38149c98106023a4e3c2ab2431270606b89b982964c2a4dbc14b1d2d26d606581b093631a0433987f1063a44e2411c4011046335a4c7c281242d066e0cd8fce812f021404b4977874229d24b9ccc119220bdc664496d817a0324617493d845e1f8a497c6491efa12e248bc049122d24761988c5690a715d42bc822b04190b0e429804d0585237e46f8c6c858717bc2f983b10586214a48bc03b0af215dc04480e9005923fe1b2839291d305342ae8f5e91cb067c86048e198a6318c2cb8c5891bf24f463448cf996231b40b18c1f0b8e3102462c07722e922e663a8c690b2e31f2431c86319f9225e44b89bb13be145c4e44897912e2f7428e8c02912f146c28c8be690cf33542be8c8a90cb323c2598c3a90c7327c2cb8ce090b733f466d857d1925214e0a881551f0d0dce1b98bb289a32ce42688bb4901f203c654483d99e632042a38cfa9063066c797482b96720e7457c4017802e3cc2414c4291045209611d87e2904708e42a9482183ea0c24146481d8aea15dc26c83fa9033320c2be8c96902f04fc0df481598e6319a407cc3d0966328a406cc93195e097c61548079926331417d8c4c900b15cc2ba807900ee173a401c6190d223dfa3fbc645195d1fc62b9857904ea08c40fa47ed81de47ea3f4d2230fcf109424747e3884e154a3eac5ed0be2195a3dcc9d513ba16d44ed4799818604c40b081ae8f1b1e346d481691a251e360b2878c89171094245850e8f2b10947f5478f971e2e4a3c6c16f1a411dc67238ee50a923bca3b7c5e908d51db66158c4d02c232023b4cb8f12391d761c0838510a51d5e20790428e8b11f4234470b9b16115c76a46f38d1231fa373cee71dba113c6ca46d380ce01ac287469b8c4e20f233bc03d2459001e20d800709b200a41fb458d8b1a199c34d90730ced1b26025804f09d519de5038baf0a6219da34dc6670b1a2ebc5c28537140d19a630a8a3a8b1b19a42c683b51665) (ReplayFast.packedGroup 6 0x76c0ee8013002a047c46c401583ba00fc00a909b11f100560ee803d007e00548c088f8802b21e4143881506f608fc017801900e20824168880b002a01b424b879710761b543448265128501b645e8603118100560ee8013002a01bc036807100e6190c30f82c70c920c942d7894912864bfc1a242d1902a3bf438284970daa1a244614287902a077401e803f0bee460421f4265807a00fc0ee91810c0620543448baa83b7076c0eec447005e0064038826506a60b442d7828712a207744a385b10846253a143c28710f200bc442889905a216bc0ee83010eca23e2168c26511fa08fc44c84470c3e242434a85fb050e21e41c082c7125d0a1e017806d00e2099416f844705a20a1a253c69506ee4eca1abc39d21c90c0613288fc850f0e4c97b426591320054487807100de0d5c017806d003201cc40a86cb0d2a221448083010b5e0a1c47c82650c52082c47d88af0d4e00ec01f82e5067a45440ff8e5f095a36c2143c901060216bc14388af202e41743474301899a23e4272802f003201c418084a711f50c060178885003201c42ca820b060113960178885003201c435c820b11f60c06457833d0601133601e803f1061129e1049008860307fc726428786020a1a248ce771a4e098c727442384124bfa1a2c3450eb50d4e00a890e868b16e42d9894c868318c42408466864b00f401f932f0b2217dc9634301807600f417b82f91b5d0a1e01d803d1ca20bf46de4015802a20520eec03d007e4c4201cc377059900561a08015064a00e40ee8fc3058e0c0445541dd80720c941a0802f03ba220a01cc3250682005401780391116220c43f83a11fea214201cc325002a17ec01c88ab059a0df442b40398682005430d8039007a0eac18092af058a0dc41438878864b0d0400a864305a20c9443c43418d0e1a4c348811f123d0c9600a823f058e22bc180c0150bf6186c01c803f1f2a0eac4228db710021454404864a85a300bc0368039007a01c430a824d05be0a2a166c3a5059907760ee887e859b090c2664015802a1392132c60304c9005645788fd005e00544424265807a00fc7db423f805e221200ac23f002a203a11fcf950d62240442187e50d2600fc19e86c70a4a10aa00ac015120107ee383939e83bb1ac42f0411f807a00fc3068592805f08fc40a89010d122064166802f116e005446981db113a3c041c081dd067a0b94211402f859a205440c8601047e240434486a5052600bc0fd884b060222ac1bd911f106e20d441787f30ec61f940e2834104ca0b44460861b0b722ea442486c51efe04ec08f42d1807200fc30288b50ee614943b4426586821f9412086a50d9a0b9c0ee9021068a1f3c13282d0860307ec1668819102a240412981db112a3c0441b87f30bfe177c45f85b90aea18e493d88c083f7206440a806f00da01c403981fb0eba07ec0ed881510320e14480823f002a21620fdc23f0d9a205448086a5059a15bc00a8689202e20dc41a882f0fe607141a981fb0f9e3fdc248830103b6236c19288cd0d3614b47f18768864b00e401f860486032054480823f0d4a0b342b786cd10320c0444c41fb92020ce41668815047e1b3435288190ade0c043008689007200fc171832503f64e9424688a70c4e181444d435392020b3440a823f202e20d43f286cd0d4a20642b783010af61a2436890550d8e4b8c1a98ff705c612940fd86a1114a4ec445044a580de01c41aa435380de00ec01f8071094e12941aa8db886033c041c0833d05ca4d1a166c819047e205448086890d4a1b34037803f00e2213c41a87e5059a0d4c3bd891f117a228c19e838106021b1a3bdc03d007e1fb498843018ef60cf417291ab060212cc65a47ed909e20d43f2881512021a2411f86a50b5e1b143f68899059b240401e803f03b6214c3069180823f0b3408f4853923e22f408188d8909f205440c860112021a2436a83712022205448086891032180436a806f00da01c4039875c9063180c2c7481990f2348c47e8249047e20544808689007200f401f861b0bf6185414591f3058a0dc425c8837100219242d785b90b1e23e240ac909088f184401c803f0a46111a407c89903b623223f6c33d115d1ece021904483b70bac0ed47738a5a1a6a3adc5b512811b662fd86d88d2f14ac8e045838a56429211fc23f120115de1f28f6a847f08fc27288c9020622ba272c06f00da01c40398628847f3ebc11f443f8bfa180443e423f918e08fc4ab422b885631fa102c3c500c61ed48a583e683c315f40f0869683831dcc0db41b38062010461a419b852e0b3a075cf6321be0822071cf5921020ff2067d109002603aa02cc78f1365003e525800f086a016202dc55d0391016627083d10bd610fc02c80b90392003c02c80b924c6019c01c80931f0e054c0e14059810a003c02c8a5d18ed0166007808500b2016c05c85730af203040668c2d18d6038c48b9113138e033a071c0390af215dc4f7400f985603140d984e519be27540078ca518aa031465484c7017630bc48b80c5017630bc0428c6b017213841e8880f2422064c224903c801f30ac05d80850172066c00788530b06313c6168c690662271c638400f8336038c61580bb010a02e4007822b22ea30b2007c19b09ca194c0d98cdf13aa021402c805d00b613840e0858318f231a445c8c75078a131c1f5924b0f66))))) (q (q (q (ReplayFast.packedGroup 6 0x9c24a3ca7f058e29223c0cb35174a2bd4546839d0f01250e0a19230928330249758c06926f011c02280411ad924be01980370062344247ec8fd125d230602388c0826704cc6cc812d1b41236e46d8ad3173924ce1fd8ade91fb032447e492f91fa03340628d1c91f3279416389e08c3b187451685b5145116ee2dd85c30b6e301230ec5b90c39236e2dc8fac918f032446d4325864a236a38dc13111f10c9606688c6814b0224180408f810600c438880a50e360b1c04740a5864a1c84052491f9c3a35cc0bc8df28d231a446c28e3502f2381a42bc85310ad24762f682510492433246fc0cb11bd04ce09981310252378a48bccaf0d09243e02680809213242477484091da9242620984051dbd24061188237063123f647e80c30196349247ecd17018e386a46cc8d91ab202ec68b48fb9b1605e470648f9826e04ac6cd48e1876e068a46fc0bd1b15236e89591271ae1236606180bd1a05234e50485b9140523362a78e808ef717ec344892e85df0bb417787650ef60f3a464c2c7151921ee44382c710f5219e0968866918f02fc6b048c3809e105c04041af826206ba460c0411aa522fe05f80c51a011c8e3919234917b039408a48b7828248c245ace1702f2365a457c18102f23672426c047109922ae0cf8508914f028454848a58e6e044a39ac81b21fa1cd2451c41b09b214360a1850c9143010c0669044913b17ac22147858f0a227411282171cc122763c28e59043639ca3c2c219044e088c72d47839cc6085c73a4111843e0cb48e687830f0a1cdc3aa91f70221226e094832d0032226691c834680130a5c004456588ae159244ac9eb156e069c4bd47bf880a11342b2444f9ae6113c73f44918dce11442268d8884c3087c1118e4e84bf1244130825e8eff02c41c8429f83fe14d41f2829e8c5707fc34345e585d6264c2f2867d0c5626241ce8c8912e118ae4c483a1135d17962f2895d073e26222f2c2eb132512de1e7802c85870b0c2e4443f8296037c21f445d9e2e071417483a1096d0a7e04f862b1f7a0a7c3bf85e508b9005602480148b0f04b407282f90201000620580c708ee1f043df87a30e3200040484465839e07ca135c26b04fa1192154c03317a509a60e682a90b0e09a47ad488b81ca487a442c6cb2339220e009909890ff14644ba90d50c4121f627789750a523c4a43cc1d50419219e09981371b31219670a832d1d4908be026822f010121662a48dd290af45f4773457d9a5a36fc0b08e2a84c7098c2be8a5090a715242a38ee290a301fc8bc484f856617d2425c69506ee0e1a422c531034e3c1a41fc1d70be91fe624c937286bf090c1d2835e89831aa43fc87e51e12166426086c2906305b468c42f7846a08ec058425d84ba0bdc5204819861207ca1e5c3cb07bd1fd601880c51f651d7e0978501200200ea050c20712ee299a004c2170fea1c94050800900161d7a40ac451014d203e1da90a890170e9487d480984620c6a362c4dd08f10b2630f8837106a200498087e50c8e0b2416586c50d8610443f9c13b24151fb60188035006e00cc6d68d0b087236aa3edc5fb220e25d23cac3b51f310fe60dd81bd010100ae107821100fe00ac1fc4015802a1e52161c0150585122e00a848a8d6b005435a4617802a185a3e7c01526090f6e00a83da8efb005478c477b802a4b823bcc0151f451da600a8fc48ecb005493f4763802a49e23aec0151fd11d6e00a87da893b005424e4257802a095a368c015107d1b3600a8ff28d8f00547a8468b802a3d02016c0150059020600a808084bf34bc12f8e52815f18bc05744bd8bfa1a2c84684bd1f251aae24f849907fd082e31e863504151a8600a84251f991a467ef818502fe37ba266c693149d00be208802e83c308840f044a785ce129a1e9c03507a5099e3458266863f1464266408d811a0c7a347c68d21851a1e3448c428a430e7429045958a52165207ec12901f90c0606a83008c97100c4b6449b89364e5a324c0bb0ef118a6009909e8bff004c849431b80260c6a190c01306410c76009831c8bef004c35045e1832647422efc6730cea19c418241238026048a2d8c3af18b90c4601b83108b2b145c842457b802a10a411c8ff281fb039407e456f84ee4a3a2b2c187025203942648353230900be2a2802e8a4b149471a8e49031635a2292c5251d8e05fc6ca4525830606046c244e589ca28342978b6c89cb14c429689fa8847108c1c283831481133634c91048337085c829819a895b013c0248e3b1ace113c71c44a59fc641cc83783cd0832106c7ab84410aca1854932447988fa40e4234929d22d1111e4d2870712e90c7e00a825524f102d607791bb20bd02c6009831e811702d4058848f01160a7221fc0151439108e886897a86a71c9c3d880a3001a0f9a1a2c13305f60d1a19ac18103610c9601880bb0e190c0623080b085a305249aa428781de067c3ff426580f201dc2e9423f8d121a5456541dd806600c468440cf8292033a0edc015269e4c3208fc7e50efa1aac19e868f066a16bc97a411781be0b02049d239022d01ce6e181611a5d01c630a824f01260a2a037c16323c901b60cf9058807f00d487b403d80260bbc190403b825e044a017c135098a061c4e69001103500661968cd8802b076c0ee802f110a232425288af102a005401d803d06320dc423c8496802b) (q (ReplayFast.packedGroup 6 0x268a385ced314fe39ea373c54f136919a64b687508b873a042268e7e8ad33b9c8b08e86856738546ef8ea51b2a3b1c7438e6d02520cb453742798cd2485a133c36b0779036e06a905e801348144a185690c86002406d8267087a0acc840843504f247d48b882830a2a036437392a505be1fb41098239046e04cc428853d118223ec48489d28ad30024133843d01b60acc840843504f247d48b887a4855710a47b242678dce25dc3219081138e099c00480db0dce09e415589ef086222d406c908124c6298446d42678dce25dc00480db0dce09e484084ed0c86271c274856908621dac06c926314c2187413342b3a06a0a8493841b9830205f46ab40db8dce09e4004895f01b610d40dc866b253a47d47ac922b056619e48c641b9a102190c4e38aa681b727bc82889ef00121b9c06d895f04f2420432182830cd61f9c460891f138e10c429e88b515c62a642e185251596089401b81b906ca1c2a0dccae301922b4c3c681b893df1b9c50a4977a0a228524afc2790012257c4bb8f590cf2465c21a917092ef00244af843504f219ac84087a585061e924b1c4911425257e840896312be0a0c23092fb09d1257e004827912be3d6433c91970b89257e4b180090dce09e484086430cd6271c218870b0b86257c1b28fd90df9257e3c6895e92c71b9c13c90810c8615a48bd895d12d2293c0b28a488f4b12444fd470b810e258a373c00901ae053413c81be8923124438586e684f3190c8b587a512ee09e23d2c14f090f26cc1aa427984f227bc00487a5090d27be7c184e88f4b4204915863b03421e942358acf086a4b0a243c6432102271c243916b001213b414191e713de1e3453d84350862170a53dca7b12d109e60048aa1090e09e4552c4a3072a0e4c14080b095431a0c7f184e884f345ac1da82791241274e24887c5019603046b445c38b8637723c6c78d154a36a23c6c1651541170e77a8e471d0a364c7098ef31db62b2c0648564890f0024243814d2452142c21092e50b8516de05f8564819b03040668d7281b73c7c06d8568890f15748ac4279a456479a004c9430012190c4d989cb12ee0b8481a82a10c2a49c2004c0090a3e13a2004c6432102271c00489d309d21e342b4847d050615a4243847d210209e4093903d118222fc29e895f15f6247c45a8ae3044a16dc0dc49d3829a48a400490a70aba4acc2204009a2d6190c4bb84e90012274c28f804922d615a423e84870166008c3e748df84960e52004c9d322d605dc3219081138e13a429e92fb05061e34004855b1366490c46f400993a613a43219081138e1e3497d82830a7a45ac0bb84ed136609e48d3820f024e2bec004906513dd2bee01980311a251e362dd855b0f1a4d224e9d22915f645a42e1c1950dfd16de2e185b713a52b8e6f78e49030e35a2155c2ab206a3cd250bc84f1ba128562b484e89427285c50a86f314252b1e06280c71d0124de7ec8f5880e701cc71747858f0a053c18e4785863a416c19045bb958e25a2004c8bf0c86172c3c289370012493c0d885bb0e92365c6a18edf1dee1c845714afb8aba45ba572c4a307292b8e22b923491b3068405b48bf917e2362570c365115f128c1c9457d8afa347c6ae457d8afa059c0b188af19fd15f66bf8d510af92b760b381631a25237e10788de95a704c40958d9e9597103c2048eca907f20fc342437986f20df452b4ac99b4a38ba54ac765064129ee527816314f62a543228e7691bf25a452e87850062237a45ac8b51c952b1e52e8161149d2a9e4b488b5123e191447d4aa582d6370a550c1711c5d2a666c381791c112a1e0b08d26801338746b48a871bde002470c42f185e200b214fc3a9053d0d9e043836702bd23ee47d8e3c952b3acc0b18dd294f73afc0b18de091bf23044848a7b11be493a543ce291bde0cbc70c4a7f8c8a3b3253ec6110889165e2cb8e888da31b441cc48bf819222fa146c615051929ee09581371bf929e670b8df30c8a38322cbce5d0b2e39fa538c6451d91231e30a824b05150c96463832494df02fc0044a6b86620cbc74a432b9c0e37c41958dfc94c309dc98b4a5f91b63ba2155c2ab1e6929766938d430c8a34e2528c143252d293e6d98de10c8a374a524cee51d0a191477a4a339d0a36cc25a8e7a8c17116474445cf8c860e641ca860b0bfe0bac2ba87f705ee173a4b4cf3f1c39259e28b899e92c749b40af4961955a2acc5548103157d257e4b3896312c2257c770896893ab04b44ea48799e5a21e405849ef935a26ac4ce89a113de269a4a6c94d1a8d28b61b28394945725ac16389708aff15fc5bd4a298eca0c72199c33316e928768ed802c8a0f01ac033850693df1a2483149d5865e00220c7c18f1411230602188c0936701fc4d949cd85da02c24e5c07900ea142a4e3c4290ba626ce03d850a92ef455c876850a92db10142098e7c84170734105496584fa404a038c68504de01c43b246d187261b447bc495793563d244bd494f86ea0e0c59b428f8bd617cc1474267929e099a13fc26d04fe17d24a8c5eb0be60a32133c96712ca258c4af826712d1253e4a7895102c605ac6ed49519d7205946e0494f9c5a369c0b88e4492430ed40d1471b8c862482099c71b026524864e589208507106c1fe426f84de0a0a4a6c16102ca34124a4d231034523264648a54850b0e045214271850a) (ReplayFast.packedGroup 6 0xaac27083d10c861b8442d8ad4838f02c41cc40d3838e36f2031c0d300c6000c32181d5054209ec53e41d581a61b7481941d1990e2e5a069c1d501a6000c0e8928d0c7e25941cb41d581a6190c0018063072e09f413d932305de110a0e8c0d300c6000c32191cf03a20ab40ea41d18006190c0e880d3055b02b48ab832483a323fc1b2801301a6018c23483ef09ae013c0e840d381a60ab435d934d06ca0d72156c0d300063efc1cb82af055a259429282f2872f000c32182a085e73c0c28a80d300063efc3b5806309da463c17986390b42258a179c4210006190c19242ad86ca0efc51682ad1e950abe0a68fce854317349118fc90a1d034e00182a101a60abc0ac82f281a7034c9ad42a185423c0a179cf4b07290a86031800311d205643b5839504fa110c15081a302864d52150c0030c860a84177d0ed26a9076e3b881db1c7a150c77341db8a82153c72440638c86000c21283ed00c6076c14342a185420ab42fa41db8b9a4374876406385e6190c001842507da0bbc0ed837100c6118c287864312ca1732031c643084a0fb49138ffd0d220e5c0318471058a3c0c28a827314150e5e1fa863708dd0bce3218003084a0fb417781db05e602b4192d0ed0a1d0bce4f981a285df190c001842507da28b4143919521d90a1e212850e84e717ec93a86d883b710940a1850e80c7186c30c8a3080073c0c00181db0fee10948f7843509c227cc0318cfd18563204410840f18ca010c626800f09c200dc56981611f6a05f467d40638006076c3fb8f0313e610d4270803710aa12fc40e91ed195e33f46408c4d19c203244108acb0262018a0edc003128a190c001867308521694402889f010219e4340920505ee076c1c9421b9b8a0a5414c8d6e83df06240c58d5680e3381c4be8ec68007000c781864300e210a491192a7260e10e47c6926300f6050c306859304e6174c3388675276a46320eec2ef276101c67818643000610a4953807b0ba6050c0339307244647bc291860d0d7a0fac24c81ad0b3e0fcc8a384430da2173c2c2807083af028441588a683a30e4c98682ed0ef9071e0b08d2a823b2a1c6d9403f837221a2001cf03007e10948f78643086a12fc3f4924d0a1e019c0a18433085a126c08e8177038e068c1b281d703a242ac3218425086a493445f81770fd210b424d84330a1e019c22491ef097e17dc00184990efa135c22f883e83af4104867858f072e079c3be41c7807e047432187e91e06109428780672156071a0e8c1dd1bdd071e216849b08661df40ac88df24250476781803f0c861094911850f0286053c03d87e9249a47bc21a811d085a10cc87384490372071c867858f262a19c41f5845f0bea09bc23241c78c3a07bc725411d885a10cc10d905f0cfa484c8ca85c9123a1dfa028c7370e921e6201fc03f03ae3c0c0e386432156488c08e84d502864d5445183cf087a136c025815902ae06741438f8d24c611a49a6858f0bee4c343b2805103a1075e01f91ed149e071c4da8969026200cc0a19355114612fc2878401133225a42b48549232e3a047748ecd1daa0c941128062838f071c0bb803f0ad2228c8f684bf244637340eb41c7807e136c451814326aa463c2d38fa523da15a491181c70c8612fc4b485bb03ae016429885490f723ba20ebc5c312d100fe53c82f30c8200fc8ac8968807f04ac91181771e0610e402184bf0e1600dc9028f8d149e206c39e8737007e03242d681d7043a395a320cf03087215a425f89b512d205f44cb856912d205f409580430a92465c7408ee91d9a0c94112840f006e018c7d98ed50e7a106c40d91ef149d075e0eb870c85e719040bb92231b9a297453c84bf12d223f40959205149e16ec17987988c8315a453c84bf2446071c4b488fd02fa481452785bb0fd90fae24c84ea811f05dc0e14063808e1c3c03187a10f6a0faa001c08f0006349c73f8e7b0c8235ca047cd431dbe3b4c3208d96800724bc5658225011e000c0988d131b96352c320c64b01061cac0514003800a1c44001870d0e4a1eac051864b1b0d023e0028dcf1a6e19046c48131011d07be6a18de103de365a1f5c3c522be0faa320cdcf02c234da2e1c909149e04c40198a5d11fa16ec3ab86411d02170c2a486688eaf3ba476f85490f39190611286451daa011c7da41dd83ba010c6908da91c96387471b8129103608940628756843710cc3f384630112484c180836909d619d43ac403f9d023a2406584130e1a00fc10d82271c9e397473a83090502477a2d6c2251f66103c21c870a85e71d243a587370e321ea408941d7a4ae103c77441d5a00611a20e8c1d105e6075c0ea88c7231a16b4320405180a20aea4e3d03d037306e457149b581ae071a4bec187031236120dcc1b912f926665c98b8f16e1265e5c98b8f14310cd605e8334932b1a247bf481581822052252c51f09491eee2fd87ba868b087c1a248bd825246421b3c0f506cd206609488bc84b318c412c468d8466206205ac19d0169082e114820a833701140cd422b8d1a08aa0efc1df1bd6060c0be8e0492ef38646f881791add25b64ca89970a2e26620efc1df1c85257e5388ec0923f0d941dd472981be123a053c299017e029c39482ce91f739e46f9832d1ce91f9e06a87e6918334540b78d98916b34040b78d448fdb206c39b8749035d1e964d7899d0a5a))) (q (q (ReplayFast.packedGroup 6 0x43d212cc80f0071063612c858104b200e40ea894f07260d3c29e84e90b8606342d08e8b2172179c23a4259889600e20eac44b013900e601c8467071e11fc7ce815904b20f840ea8b6f15062cac37782c389462e220eac5290d5e075478e87d10fa61f24421831f0de2298c1d28aac84970c7c5bd4039891a00e455a8a4d16de0dfc07d859907324e1a01cc48d08ce00e47c0815921ba23c41b8824b16562a0c3c686ad170500e630a848d08ce0e3c5c48b85156a16841df85fb217220bc0e282c316560e4c01c8ccd232a2a0a161c2c307c5123625c848d0b3316647c0448d89720e3c233852906f6123225cc38f08ce14a435785b91f02056486e837103aa12e45568f0f14c5179e3e6831e8b730e3c23385290d5e33ec8ca85b9105e07144ba90eb0dd916e629486af02b20e4c0ea8ebd09722abc4d28ac08b37253c556837d158116660ac8390897314a435780fb063e1a643e3887f038a2ccc4058a8a83ab0754594448d87323af2233cac3071e2e2c2338b7d063e1f1c78b8a5906fe056459c82e704820d82233c4b902b22ce4561837517160e3c5be90dd063e2a443e38f1709190fc6024804f07d9092e30a815702a618dc7a9824b0f9e1df428883f1096e10b423344b995860e3c5da851b1716125685c88350f960c7c5be447595662de419e8ae888ab34a46da8e1e88970ed491543e395d63e5454143bf87062ad21c7c15901390b2616a86330929008601092d885431c5c57441d5950207545594245858e2a0a04ec4a30139028669f8ebb02da377204ec18d1332027405092fb0a3e06847ee40a1813a26640508481077e18c428f92bd0ef2092c96641bb8d121b0a050c0a1175e028459c80a1171617ec57c86b705d22df434981ba8143028459984551709028604e899905422cac357932101423ddc4208705048a0b22150c37d0542198c5b742a18d5e4c8405087ee848b1a4c59441bb86fa1b3c2f18558813b02740dd899884031a6c38390f48377147c242902d0ac606ec36f409d813a06362bf8bb0813b0a8404e8b2b21022e141be8b830c322e0c5af8b8711da23bc100409d93320a840c68b33013a1a74644409d964e2cd456c8a75013a0914598409d8d12027441a82c9a73e1474594409d9fa60e6c35c86350d121aa43f2811f155a2ca428e84f11e2a027442485af148e0c5c5974245966a3b84594418d854210f40c682c9031a0ba435b837d07c6040c1c7824487c72e942b886cf16f10b261be8ae715e20b2457a438f96ea2de4164c689071e46f425c424596ca2da45ae851d09e21bca0c6c37d0d723f4c644839b031a380c5bc86e9150106367e9839b0d72322431a85fb15ea22c453388ad0d521a2412190e509722aa416480130b5e16e40c68aee840315c436585fb0d1216d435384b90ef620dc41a87fb10021f942cd85990c8e4c4c361821707c611d4225813b0e2a179c15f876104860914081820088ab2bcc5bb83a11c050a8622a8b8b1712197c5a6837d16220a845e846638d260e1e1c38aea8cbf2cac57583a10d62201222ac45506e5123624b8af888ab123459b8455176112362468b33164e2ca47c286930a3a07ea246c37d0d5e12341d0877f0bf6186c57385331dae33e432f8b790cc61b3a246c48d0eff2ddc3bf8b66891b1abc246480586fa49bc7bb448d86fa17ec30d8f77091a210433188a88dd317ec34486e88fdf0df42fd8f77059a2104382888c83ab0dd40ea46058fde4bc2260c6051e4a096208fc2e5023d0c9e989832709811fb63f7864684e3185413884428f1b0e943c647e99d6e38042628ebc8913181c80e848904b10d7e1d2938b06bd1f9e34a88848d9f1b2c3498493216a1b3a3dcc25311e50d4631982d5259507561d281d506a11ea61c9839505da0794058478da6c63bfc1af46398f1a18e475d479d817e27523bfcf850e0e1b3a3b8ce791c0e361474a89d51ccd1d664af8e7889ef2edc27b8bbc883b08641118e5c845f1074906822e8eaf13841e8889c862b236c5cd831517551cae5dc84f3176d1c8e03e8075091d1b7639188570db91c8e42b8e408dc343b431f86e08e17119c94d84688dc301ec07082e11e9643b236ece490a8a38f22d6c5ad1716149c5b646d99d8e05ec70a46d181061c8a33ac0e5121519a63498db68c831a54173855881db0be407646398f1a391c0b18ddc8c3b2d445ea8b1502062fd22fbc41f08320f3a2e7c68921d117362f682bc8b87170c5b784f7170d16065c3858116dd170e27984ef16f116f61d089888b772e544d18383156d169628e8b7086f7108c4d68a5706fe2b021bcc37b06f2291c1c28b3686f7264c4b5837b1359167e2cf85a48b5b14b42948b5e8b4f092c01645a18b42146c28c8b7a8b43259c4d6459f8b3e16822d2ce471dda151c77945a19c921534777459f8a7e150c72045939ace06146f6446588ca27720eec013093207722c2c9db0dc110f621e8baa8a9f377c6a081611c9115065428ab7172e4e14596446f929a3592232c9bb1336040c4c8443d8b7a2dda045c0d5011510a6120855887eb355c14b8df087db18c423743eb95ce0cf455843bf8092013c23443979d8e38d42a48ec0864b0ed49a642f38a3642e2177c36503450abe1d08ae6855b03ec6ef42ab939e3922150c693070d075677f880a80c7008c96840038c86000c03185750fe2) (ReplayFast.packedGroup 6 0x6da2e8c4350a2516ee11a831a821708d418d810a8b731d6c0e145ad8a5214b448a45538966040227bc13b027231b20f0c7550f42078224ec0450086314a1ecc2810d19071e34085730af20f640e34297852e25da24bc01d00ce041220ec5ef0bd6107432b446f80d601a42a94467990231340b0876b18551076412865a87ff1c7c4e68208865743f445e407d8d1201f201cc32b065a00e2049c0931e99047e08f84f68747053c4288354872710743c143878a322a020efc9eb14120cf44f6416d9842305c637816d187105fe1c38d0f02fe061446081de870f11bc24b88b486df399c5358e06859f19748c1865a8047008c0f9426b8cb6197431685d08483000c004409781ba025a0e8cdc702c238ca0e0c3ff1dc500861a7802082e70e8c1b9413386ca0e42069c5451d3d02fe01980371b950086251802080730cc47314021807241cc2d680bf0072008408d8f5f02b2166c0108f210072067c9a68e2f00e618e475484350b720742010c5ad02b2166c0b980bf01a6008401c915b0b1240dc54d8ebd199a3a3c1c3919508a9034e2d690bf0266008405f8039097e05dc06985f7254a070431c85f71c5e38046e18e53086a10e4021881b043e3acc755873d040f032c92b415582aa2872010c02102e741cc01c40218b5a05cc05f91cf0b12037401c80210f720b3a010c0bf02e6008401c8f7b097e05dc2cd8dc31c02206c0ca81930e7a3aa46c0872706e6075c10382d50c9249946974173804216b401c8643097e05dc0e085f70c72370c7178e01103610e421a873d1d5616e475987c30816032c23d4021817e47ac01c80bf02e60e4c1cc82ef05aa442408c84e30cf209ac0104173807202fc88481190cf205cc2cd837b0b76093432886dc82e738bc3238e8e81a70904069876b1d1d0286050836f02e605c4689436f9a5e05bc6e140bf807241cc05f435f97622b0419e8af6859f06540aa91db06de19f423340d381a638a2120ce2902c636f205fc5ad017e07060ac859a817f070401c84bf02ee3a3c73b8223032206545f181931c023aa46e18d811036226c05f879d05321cfc80a8e650eea477c12d82ce838300e40bb81c126624204812934d064a067c0d088ff0b3638046c08e8f1cee3af43ce831f1cca115c0158eae838316b40ac849d02ee166c7478e771c5e088c09b80c90c8a2e445cb8b2d172a2e4c55b835f0bf6190412081c08c8b38bc75e85e70a86151c75d86451d6d127624e85ad82b20e4a24ec039097e05dc24e8191032a2f8c0c9865f06f649942d68ea88cbf12740c9819500723dec7f081590b36075c754449d80723dec0ac90bf0b3617dc31c8e2f199a10d428085b9053a1272323cebd1d6e151c1c34645a212184e21a85f780e62b74690816d1b5116e62fb81630b7117de42c8dde8bcf38bc2dccebd0a923aca2d6ce8f1b0238046978dc30176020c196881b0e7e1cf43c58727068a486c72991df1cc9168e0b08dd68b3315141ffc6451de1015e02b83fe8aef36cc70e81651d09150610d8e791cba0a6c6b9452182c234ea280c5ed2019134e318876f0cb5133e17d8e748973101c2068eca893b15045c9449782d2059467f445586e614b418f4387972633b455b410988aa34341c38e1e80430424010810a892b013c1e4877c891b23245d5446789c6013c24e427988824b9413c92ee8853299c3098a8c87ff0924108828a87471a941d143eb89ae134a16ec4131141099606a82dc845f08bc2d182648423437c7b082ba81670844107802300ee02ca1f1d28908d50b7623082dc877f2c9c5b4871715cd0e7638f8f610f210bce20884771fde0bca1c3c8311b410dfe5088b9286eb2cd419e8ad8863f0fac5b4411982160424884811885e7104428042dd8832123a0cdc0bf03350abe45e90fd19b10a860328a1a84b31acc2bb4039894600e2125cb7905422ca208fc4ef0e5500e61258039156901f62da939f1efa1eea01cc24b15820e3c12c85270496047c55d83e5049600e41c7853d02b20e4c556837d1d5a0a0c35583ff07fa3ad403c807d0bee072475885511c55047e125811f02b23f4c5568aa90736380c559425980722ac4125c24b02b21602125c259071e092c29381590726253c5d88af7069e0cf4746425982b20e4c125838f0706149c75e424b80722dac01c838f05e620d43e5831f16b9047e08f8ab5023e2b0408f8039071e146c56185ad15623e1442188470f961c2455f868909e60804559855502c618820c6c37d0fb5047e0ac894f071e06342d0811e831b2e2c5c48b2b0d2a0e1a08fc03902b20e3c2d6811f031a2dac7c288430f96092a0c6c6af217220bc0e28f850de20abc593411f871e12545da4039807205644b04039807206345c384cf15d6047c2258b2a823f0cf41ba8497073a14843c9811f1705063601c818d04b200e40ea84f3069e14f42748ea3217e11d407d8dd684b3075457a82e504b229541bf8159166a090416e836084b32bd412c8b3506ea0b7424b916b15190b763c987cb063e2de212cc3b505ba19f499c418d807207540c683bf04b22ad21dfc5190a362b3212cc03903aa06341df839906f62afc5608aa9148209643448601155a0ba421443bf957e2b0455484f3077e19e435c8abb0de62af40ac8aad06fa43d44178f17092e3e5c53143bf95520b743808aad14c60e961be84971f96)) (q (ReplayFast.packedGroup 6 0x5f474344a982ee3a1c0c081831ae639e486084a901de415c0448db31cea057c1b286291cee0be44bd44a9a182127408e447b825604c46f990c11b6508be26a8326827f10d47428e870a7e2dc2011c14b1cea04fc6f9814d1d0605146d9807b01ae35cc1178e810abe3a1474384b1030e1314195881b05f61ce4727872f004508be03d853d027e37cc0a68e83028a36cc0a5812701ae35cc0668411045e39fc2b28e86845f3a0c6d9822f09621b6c21c8e84845f104406680331cea37cc00284a91c9e08bc011c8bd0b0e0bd473b8f3b0502008a117c4111cea1ccc3e18fb308f60e4c1138643045e3a22254c0e522a60bec25446ad898a28d2345c23b0d150cd62a183348d57150c74344c7898e37e2353c5511d411a962a485471d351a6e6a08d210a8e34f234ac61f0b6a1fb4669468d896213f2342c1850662291490d468182062eaa33fcd6f065e355a25ec4bd1ff519e600486058a3e159a2d4c60519a50cae195881a8b4f012c7184125897a049222ed2ab08ba16a2127c24f0b4d19ce09780e5103612c490144c7898e131474c466d8d124712331c46b08d218dc56743a79d8e38d40be8e06873f004c960433386662e9204dc609073d00b604d802c83f307e41d38be113f1197e1638a748cb7452431446578d764db49a6465381124a12328c1b912b9191e4d68989134e26a431589aa8c8b28144f681ff13c9190682f81b8857340ac15c85f48c5b036c0dc43eb81aa40f2007c00f07d509c600782708c33003c370429d801e0a7213fc00f04fd17fe0078a1684df003c13745f5801e213a2f9c00f0ff109a600782688bdf003c92345c9801e17222f5c00f197d022e007808a819f003c06745c7801e49da2dcc00f261916ce00792828b0b003c9a54579801e46522bac00f24f515ce0078f968a17003c37a4505801e3de227bc00f0bfd139e00792128547003c1514305801e0c12270c00f0ca112f60079198893b003c8cb446f801e466a233c00f23191076007915487a7003c6e8439f801e3d521bfc00f0be90c9e007868486430df459a430d87522be217eca77152e29a40818a9284c70c8c13141e98e0e07a2147c39f1c0501663368058851726ac4c9871713110a260e386f084f30df45988ad9166a12f459741d183a227f2131c9e1070a282a12ec689273e20d43f286cb0c3216d41938686848f14f41c74245848a358c0c0817d1aa909167078e3e840b0df45994203848a29320fcc9f9074227d20f0c9ab133e2624081899283a3282427889fe838f25741d6898882f70744699417994160e0c4f5416d825605e2091c47d04f10446294900480b704ac02d40f181e2048a085c0bb0da1025e2958504806f00dc102408585d61ad202dc17b022101663598202800305bc000400f9496003c033805900ca016c042800e80b3003c02c8096810b139c237804f009a012c2ba8084812f11bc027804d009619e433f85730aea1b2428387af127224b449889350b6633dc45c4059801e11bc027804d009619e433f85750d9201642ad80858f5e218a02cc00f0cfe19e4364806700d6142c2b5400f80b2003c28f91eb021602140b6800f0a3e091c21a830d012d042e02c800f0a3e47ac02c800f0c8a02140b6851f012f32dc41e8b92810b05b402c800f0a3e194c4cc893f0eb6025a02cc0590c5a003c042816d0a3e2764320858922510216042810a82db003c28f86790cfe13a48f7841b23da13aa042c5ef0aea15cc2e585eb0cb61f8c03d9149001d016602c80850217003c28f85ef0bd6195c2c28c8113d233ec67e8cf30a8e276a042c5730bd602142ba85cb001e17bc20e865b02161f8a042c00f12b215d42b985cb02da021428f85ef0bd6107432d893d13d213dc2f985eb051613841cc82f5101a33cc20683d282db171c007c00f00b3147c2dc400f8a3e071c00781f902da078432380590cc626c413141f9838e1fc434081f90162003c27083d10ae60784233885b100e25fa123c5ef0bd619542c241f98a3e071c0fc866308ce016641e805883f3003c3ab41e18ca61d5a007c1c7251e147c0e385730af2444c0fc825d0d020c8428a8945069e311414781c70ae615e488981f90a3e1a04190843504ba161416a834f188a1c0c2ba85f3106613841e8882304b600dc01088cf048e2254433800f093a31f463381e10e1d097634083211052194c49f82fd06fd07e63b581c78a3e17bc2f58695038e097432b868d03f210d44a8425d8bd619cc33c867f0be61a0441287e3063a08d41448c93122e333412e8cc4838f071c28f8695086a1db432f41c7928a147c34a8825038d1a562f785eb0cb616162c28cfb19d61524640468d99fa13841e886810ae615d442d832105fa2b42147d139058a15cc2ba8987130a25fc4c08979105a0a3c16a896e851f1a0418d892512e60a3a331c0e1084a1d72316c5eb0ce61b8a0fcc6810ae615e431681f88cbf17bc2f586572299071e3f182350be617ac21a828b038d0c3618682628c5b18b418e46478bde17ac5124645846e44a2320c5ef0ae617ac2ba865b0b961fdc65b8baa851f15cc2ba897f1302261c48c88031305098e14784e10ae6333467e8c2b04c6324a17ecccd189a0bf4649410b8d0201ec0854085810a31ac0628c168c5b13841e885eb0af208cc86643d399260f4c64f44f789ee28bc63c417982f2) (ReplayFast.packedGroup 6 0xa4c40a8e8681070ce40868021005e387402d8035065e23ec72e8083023a0ffc15882b708cd020e743802f1c3a00349028e8300ef151c4cc402f9d0e0d1c0c98d7300ee3a0422880cd005e3a0c0a6812f1be600d40bb800d025203943df8e7f009e106c30b92151a4e48d4392873b022612fc78f4077832a39e40c98d73005e3a0c0a6812f1be600d406f8425121e020472e82bb05362202017c12f1be605dc00684c5032606546b98077028a052c6d9881b005e1ce439e8e810e321c9c0418d27027e10d42188a32810736cc73c8df3006a05dc04180bb0c921a141498e5d01220ffc0104135839a491203bd267032a39e40c98d73025e37cc26284ed006a00346d980e5005e3a0406f81350102243c2d38e5d05760a6c4474035801a01dc03d81c91d0e0c1470e806d006a275c6d980331d0604ec1098177001a151c47a8207033a35cc05e81b70e9a1d3c38891fd082239ec2168e80840f0c147418e1d0a8e081c01a8339001a23ec576420793ae36cc01a83051d0604ec0bb800d032a067c0d08e1d1be63a1c0368d73098a151c05e802f11163a0439b84350e9204740d8407f80fe3a020f1c43508723a041038e7a80ff15247434035842601ec03b807f02ee39d43638233047639747278e89039608bc70e82f3066a0cfc74081e31cfe00d421c8e7b0c160f141eb87a70f3e1d843d5911107d20a4c22491e7089d00d62cb8e810196393c01a8e5d008a0034742805b119a493c0958139026237cc7418db301ce0b442ef860b25ca16442d58bf683c705dc73a822f1c3a0cfc74083d10466393c01a821304760bcc19a807700fe01ec3638e5d008a032c7d9874f07aa3a240f1843908b10f56742805b0dcd078e73a823b05e60cd41198e4f006a01dc03f807b0d8e3974022822f1c3a0cfc74080cb04260f44387875502ee078c17a80211f690f460958139026237cc74188771b650cfe73a823b05e610c4119800d045e387421b858f086a016c742860b1d0e150c4e243359d12104c2078e81086239ea179ce75045e0c3c1798e86861f349c70e811d02ce487473b42f39cea08bc70e8d27018608cc727803500ee01fc03d86c71cba011411d8e89042605dc1798e83060b003485942f3827210542a3924e845f00342c441359b661004212841f08323a0c73d86db1cfe04d41e2845709860f9c3d6872f01fe154c0b4c2f5004104be0c88115801a070a077c4db09aa0c12006c51f045e00340118df28147250c6f9402381de064484e400d801a147c1174011813a00943319232801b004474081691ae6033400680231b663a1c3df84a51cfd008e0518011004500360518011001a36cc011d2050ac5003622480a31d0a00447408169019a35cc08a800d1cf6010c29e8033025203940978d2701ae4994011843b08d63a1c3a285f1030e105c1e488c308de084c25f87c50656137420981ed1d12393c34584ce82d300442f083c7261217bc0068e7b082e00440518746822b003473d801124ce36cc0518e8509623a0c2108115032617bc1e3874708f104569338db31d0e00447408d73019a1efc73f800d1cf6499c6d980a31d0a12c474180110792045425f9261246504569338db31d0e35cc0c380111d02114429e879b1035028e9338db300223a0429e855d1d0e3a0c26280a31ae6061c40d873d0f861992051ce8724ce36cc74080d1032617bc1e38d2708922b1c20884c501ca04a4019804308ee1f1417987c10e76045419f8f451ce900361e89267001a1b6c2ae8a32801b499c6d9812900223a0429e8169001a17bc6938ac700023a142ae8e870d5a3a0a006c0111d0205a4205853d1ae6033423b87c10f7a1e8c39083d5001a028c0c38e8682d311241e38d7308a23a1a097c16f21de4972008c53d01be15842af8e871d063a1409784c50a9a39ec257840d02d236cc19a890b00220c3a2a6ce870ac23a0c262855f1d0a14f42a683c924ce36cc0b4841508623a24693842f250205bc2d9867302ee061c1808d728a9b3a1c2b08e830abe3a1429e8e7f080e05a41a3d2671b650cd60bb82c082d3131425880e502d23ffc0c3816f1ae617bc693422f80da38720b5c3c924a505a6258867480db3a1435581690a9a05ac098833502d2053c117805b095201b445b8df301fa1cbc3a581b113660d1a036c013097e0cdc6f9806d09aa136c73c85e5064d15368a78db2866b3a14741854d034a0cd21a3c0cb017a3a0400a8d72866b159c4cc422f85ea05ae1a781699d0a05a41a38e871cea04dc02d81a11ae60cd43a487370a86067c6f9822f05ea12a40d289a30ace44246d9816b19b10d1e02d84a912b908be0b48e75026e016c74284a9034a25740d0819f1ae637cc74383350a861d2c4d1872f0ace03f49028db282d3016c74284a9034a39e44ae834712f6004c2f28169033a03bc74385431346159c0a18949254608ba2bbc37713250d1e02d8e75131205ae19e89aa82d3016c47d898880b73a1425481a50aee05ac0b48e771a4e4874074805b21821ffc47d89ec80b706942bb805b23da37ca02dc1a50aee3a140b58e77243a39d4010831304c2393c17a81691a4e161c6b980bd00b60d9474385431e06027202dc10d1cea04dc25488fb1cf20d1c02d878704b61d3496e88cd036d161e24e898f242e00840ce81a11c9e096c17a8df300b639e2254c4a91be6)))) (q (q (ReplayFast.packedGroup 6 0x3e64046813b876a0272099c06700ca0724099886910ba04ac4cc851b0092012c4708921120a232c45983a5110d04ce02486d30b4e012c122890511ee13cc478412b921a0074095801b02be148c099413980ce013c025806b0a1e138a099c85d0042004c9b7412f8c5e0dfa095c85d00ce0074034812b00420e2c1aa81050c5104ae8e5806700ca01a4035812b025e0e3400b412f90ba04ac033801d020e01940df8049009621a4291817e825702bc090c36d0ae9047609581391c210456439851710d9042e77786611db90056032806900d6193c00a848e81f3092416a8633204503ce732832f1d1d0046096801081df043c1fa4005809a01240258005001a0a5c43440ed8c1a1112073c04f0096019c035850f09c601242968d8d01ce249c279891a81cf10ac2778938819b23ac27788f0811b019c03281be805b05740ad86310c060dfc2e4808d04aa0fbc01680db07d9028e07a82f102bd02664d5832117610246840901d0c760d6c37f900f204a08e4887827f0981020e48386d680ff00c4225843c80ef004c3b28326808b012402785c4806f18541bf4031806218ec01b89ab1f4a0e3a01bc63b1f4a00dc03b8103006207544cf4037806240940ea8988806301dc91583b721023d64812803115ee299c57a804515e100c68128009210248ac1db8031151e2ec45c48ba703fe16d42798e6b1bd23bc2018d02524560edc1cd8077089600c428a893680630ba48408037174a2a240188646806f00dc5c3862b150500de2fd82e90012420412e8a8d06ae07fc55f803700fe0c542e5878105a61314778407f862e426c2d78de91e4a1e0473684c91cd100de246803680ef112c03b9081204a2cdc56c8b3500fe2cc412e8b2a80ff112c59b851b0a7a25b203bc07708962cd403f8b31165a264c868838e80ff112c594899308962b641c7851d26621a1c0ff8a7480ef112c59b406f80422632022c5b50c3e17ec344806f0d0e4e7c4ca86f3008a0a540fe8835059613cc27d84a70fca22ec3f9931280df19ec0d5406d956a2bac19e8b8680b73c942168ade80a7166c02989ac80ab18bc2ba40538b3615dc2cd897a80832e7455c833d15dd00de16c800c806b12f426d8b58806317ec344837d01f21b52017c0e701de048200fd0270019001642e8035000a3604032802f1afa058c0b88d691b26147c8ba400580ce01ac03480650062005c12d802f1afa01346b7804b1aae007400f830b07b209ec6a58d6b001a072c002894b01fa450c4084005809a35bc00f8031005e35f41ec8d6b0396012c6ab801d0616352c09480e500ce01ac0348065002e09ec006825b000a35a49b48f450a7a05dc01082f508b6204404e8753097e2292002c04d1ade007c018802f1afa0f646b582150096355c00e830b1a9604a4019806700d601a4032801704f600340278d89000a069406481651b2610d421c8d8b0922361c6ca9089080a1f1401b88528063341c0188035892e352a018c85d005e35f40278d890096355c032816f02c2364c6b491751b2a157c234855d099212442718914805f00bc24b8d4b0096355c01a804d0cfe20640968d6f04322262017c067003a007c03482f5005e35ac0f980310502360417c8052806301a417a801f005e35ac0f98035009a012c33f8d6f0432355c096804f1b12001468380310082352c40c82f90e7a360413a800d018a1fd442684031b2e07dc6c3402f85ea00ba020c2f5273900d60278d890096355c2648d94805f019c00e8054802b15e416f401184320cbc3d9400d801a387400a8114801b00d40178e83002a11ec254800d00b648146d9811d02c610d424e8e771d0e3a046b984510a92283c26984691446000c1208b590022289c6f98365264639e44f380f307561cec66c4035895200544ae402f895200540068e870a8e280200ac077005e3874041807f005e38740368df3008235cc01a8177002a05240a78db31cea03940488e7911f6006439f87390e6e1e2c3978749068a01bc3cc8e4f1cee263c6934091808206846b94083801a2662036c041033a35ca020c02f1c3a05dc00680bd008201dc03692051b663a1c0418df3033e06bc4d187490a921c8474084351a4e48d422485270f4a4d344d040839d0e02440178e1d00ee48146d980bd001a0394041814f0a1e100420d85651cfd024604884bf005e387403b806d240a36cc0988041017a02640bb8e87014637cc0d1881b066e1ce439b82f50e321d240d8854902663a0412d84351392349a051c077012212fc0178e1d240a36cc02080bd02ee00340a184d926aa39fc73d845708060d4c3a781ae812301dc0518e87021a00344cc8077005e387403692051b66010404c81770a920bbc74084351a4e024422484570a4e14b473f89c321020a0a048d23502161c9412d873107220bd407e40839cee01040178e1d017a05dc0768e7480ef3a1c0178e1d1d06003403b4041808237cc743802f1c3a016c00691ed023a10d40418e80808300bc70e805b001a010473a830f086a3a0474380838a922662020c02f1c3a04ac01082f500b602f4020800d010602449028e83019a3a0421a8d2702ce39dc18982610f1247f42168e7a819b15444cc409181060ce40178e1d0256016c0bb8db3023a336439e8727019a02441c940cd8082078a048c02f1c3a016c08e84351d02008401a817707fe) (q (ReplayFast.packedGroup 6 0xcc7818011118a06aa028c4e9097e030c6e180071c0238bc079873500a234bc21a84311d7612d47554051800e38040618dc301ca04a4028811281e738bc0038e01019f05f475e40c3a4ce030a065c5451d79030e7178ebd018614f42a485471d6627a475b40c3a40a030a017c0071c0248fc7a380f2800f008c003802f018718144cc4007804638bc75e85471d6e15247598425000e14f428640bd819602f4759402f9286001e0118e2f1d7a001c0178eb70a8e1e3c75e80231c5e00bc75b8547000e2dc2017c143000e008c7178ebd005e15241438eb2815710b475540478186074c697402f9332001e00380231c5e14f40178eb30ad6032c26c8eaf008e10140678dc3006604c43e28023005e15ac2818143042601140558023005e45742b540ab804638bc0678dc3026200bc2b584d91d5e135426d8eb30a7a001c0bb80ab026e00840cf84f7269a0efa09bc405000e008c3a88e2e819f00bc011856b09b6033a017c0230c0a008c71780bd0a7a45740118143026e12fc01781e2826f452409c402f8286008c717813702623a3c0178dc2817b11f405e41e382ee001c0118e2f1d7a06c43a487e10a75001e0fe81e3000d07f6011860503f9001e003820708923af426c8eaf08ae0fac6c0420783fa008c3028b5903fa008c2248ebd033a360422884571d663abc20c83f70c0a156c9614007804607f42248ebd1d6615ac226800683fb26640fe80231c5e3af42a485471d663adc212850c83fb11240118e2f1d7a07f41038eb70a8e28049ac81830a723aa446c9037172d081e0fe84491d7a1364757844d08ae3acc6c08425011507f60118e2f1d7a26642a38eb703c7078c0ce8d80817b032406180bd1cee34bc6c091e7086e0a8a0fbc4611d5d07ce216935683c73af42248457000f001c75741c99d1e087c0e441a58962069475d41c98392394a0eec21f1d1d07566e1853d0abe3aec050920883a7032c06480bd1d6639dc6c092170c2a09b427382a323cd072e2a185491d7610d475941c99d1e086411182271cca39dc1348ebe836f08ec75f841308123acc757856123c106ae6e19015063242b40bb8021066d004610981ab046608d4114800d1d1e3afc732840f065e004416e80c51d6610d469741af880e103475783c91d55023620984111d7e023475b41ab846201220d4c3c9250210bc92281d306fd069628f89a2831b3a4c0c38d7682bb28ac4d44059853e043c29a83e500b1017e2de89928017010c10f82fb055203f402f873300161c720a8c63b0a09053e0a8814e81030574040417f85aa09249be41718d2e2d6471f416f934a145c0d441678a62419a01fc03f1c4a388c2a28e2682cb03542ff404f82ba127c02741618c66026a0afd08b0bf1048e2f885ed01aa0f4a016c6c502450016002802c814700140514077800a01da0aac005049d053e0028154827f001421f413b800a0fe2095c00503b904560028a28820f001454a40f9800a12da066c0050d410236002857a810b00142454081800a0212035c0050f9d01a600283da80cf00143be4065800a1d92027c0050ec50136002875c8097001412b4049800a1b32022c005010100fe35286a71d39007600985f2803700147cc862f0ed1005e2cf8998802b16248b685d2800b0054024804f000a11a44734015800a013c0248490800b019c032812b0392001400b812b002a006c01f92db0b4e21c40018f80802b00fc4348005003621740338065003a008429e87b70139001606680f9002e0194035848f000a011400a895511ba254c01f801710e221740278d83022a224200ac065002a006c033801d83924b6a00ac01700ca01ac2478005008a006c238803f10ba019c026804900d221cc43a8861011a17ec30d837d059a09cc2df885e800b019400b801b009a0124034800521160b8415d804a800b005c032806b091e007442e82a1007e00841cc85790a0a0054002885e803b005c00d885d00ce0194026801d009201a41508139020e422c8df82db0097003410d887b1121006e238801700ca01ac095848f0096006a09cc6130c71012e022885d0042004c0278d830736056409c804b123e40a2025c01710ba012c4aa88dd1122254c08ac6ef1245012e42e89990096256c47188931256225c2fd8693205d012e42e804b123624a446a851b0319012e42e851910fa235c44786ef1275006e00b812b00ca01ac2478471007e019c027801d00360124025806910e2057c50083650b8a21d43698f81022a21b4271887d10dd04ae06680f98a7a2174073c15920e60272066c869007f04fc033806524a1005e00b806700ca06fc01f853d002e2174027804900960e3c271846d13e61244473403f8542005e095885d07e2005c28d851d02c22dc200bc01720e6005c29e813f10ba0e3c4344017802e00fc42e84970272266428380e7019a04ea073c5ad1331005e09f803f0256019c032806900d6005c07c8161029e039c296899882c3019c035851f1e06121497440e780ca01ac0338069002e03e409f803f0256053c0738f031332141c2cf40e790ba125c01f812b009e012421a84ad1a92058c10080e71725053e42e886b122622240ac86ef11a104fe024804b037100fe01f8910827738fc2908dd4826705f46af408d90ba1474436403f90ba012402581330a7a3dec7cc813b007e2174099853d1ef6) (ReplayFast.packedGroup 6 0x3b7c01d805d1c2e3bdc2db8de0819f02ec06b824d211642542f78f390d0608441ce80cb004215044b840cb9fc6070a027c04f1fc5031e7938569175500ee6c38d7d1b1e00ec6a584b305f22aaa061cea301a63a9205ec71b13a22eaa05dc24d051902ae82f80b701b601e4499408f8c0e110a046c18d1be9022e00d839480e70e8417486b108b9007e16c801e80c3064c0e1405d89723b3c2018ed8809b080c5c24047821a131a022c02102f1010e0ce8ada8063190c018403b8cfe35f201cc8651d8d00ce01c836e805f3a5476186c11d91004630185c70c1d002e23185f50246139a003c0d1032e205a000c00b0002011c7174001801600446c080bb1a5e0304759805d00023adc0038e010186370c07281291d7a1fa49a1803b0e821f7c01784351d7500be29f868c802317bc0c9800b1a5e01740638eb300023adc06180071c02370c07287e903aa070a005c0011d6e002c00880cb1d6500460088d81001614f40008eb7000e38040618dc301ca04a475e87e92686151c29f803b1c5e3aec39c873d0e82037c0f984350e5e1f7c39a832b1a5e00bc27f82f503660d0c0108f2f1d1d0046005853d00023adc75e85451d6600440198401080e07dc045403380023adc0058ebd0a8a3acc29f8ebb018607cc0008eb700163af42a28eb30a7e3aec2a38e2f000e1fa41e3844908c23abc019864b015500ce00080070fd23adc70080c31b860394094803300861eb43d587b50e5e1f5c3a080ff020213fc01d80611d1e0d0c386401180023adc0058ebd0a8a3acc06a85471c5e001c3f48e010186370c07281290066010c0bb803b0e721cf4397802f1f6600447559357231205a407f4011883e0042017c0011d6e001c70080c31b86039409484f5005e03fa008c2130392052c022400b8002001c3f4800b00023adc0038e010186370c0728129005e0134008821300e613f448587d90e5e040417a8061069a2b22030c17700c2033a039c04d001600bc0008eb7000e38040618dc301ca12c475d80730ebe147c2154073800e05dc03080cf1591018600380611c010046005802f00023adc0038e010186370c094803300860042030cebd2686062406889b91d510136005802f00023adc0038e010186370c094803300860134008c2bf0fba12c4008842a809b3a3c0008eb7000e38040618dc302520724755935709fa1f5c3ec87370e5e206419d9188805f000475b80c3082210347598eab086210b405040118a3e3aea005c00b018600040088eb7034a370a008c0011d6e001c70080c31b8603940948fff01fe1cd4208840d082a101c0d7872d02ee3acc7558ebf1d5e10bc39b9281103206a47328331065e3aa47478165027e2b22005c001000e1fa2000c0071c02030c6e180e50252333c66580110a7a000471780bd001600bc02691ff03621d243a587370e5e206c66c80fd097e124c34c82e50676470c7478777247e0bfc1108ebe809b01840268eae80c3004400080c31d7a04e4759802f00c2002c71780bd0a7a001c7008dc301ca04a422684c902261cf43e18476809b030c0008073005e106c046856f01b201340ee8e52811b00bc0068217044a08747328ebf026a394a017c011000238bc05e853d000e38040618dc3025200cc021808d1b02023c09c8eb3005e1c443a6816c811f002c00880011c5e02f429e80071c02030c6e180e5025200cc02181b1249e1d2401787371d66206c2ad84bf1d7a3aec26492011d5e3aac23e906e811b002c00880011c5e02f429e80071c02030c6e180e5025202340178eb30ab604e475e8ebb036248043a48eab0e6e206c25f84c902d63aba017c00b0022000471780bd0a7a001c70080c31b8604a4202841308163abc75f8eab011e06c43a487371036336425f802e811f00040618073087218e2046c00b0022000471780bd0a7a001c70080c31b8604a40198043249e1c3403980cf0e6e485c01081a11036422c25f809c801703cc000c0110a7a001c70080c31b8604a40198043029a15842ae8eb31d7a3aec04693430312034475485e10bde0f1c51f82b51a5e0284224800d1cca031c00082170f8a3aac20284131d5e3afc2c586771d1e394c12f800a811b004475e85611d66001c70080c31b86023c396873710361324757841b0262257475e813b04261cb43908733000e38040618dc3025200cc0218193032a360475480c10cb23ecc14c808d1ced04c60038e010186370c047872d0e6e206c25f80110a7a0e3c098408f800e38040618dc301ca04a409b808f002204dc0de855d1d763af42b08eb3029a030c6e184b51d56108402281430a3a0284010819324ca1b944808d8103d60f8c2288b6a828705340088137037a030c6e1855d1d7612d47558421008a084c75e85611d6614f40038e01025200cc02180fd0326360406084510c461efc6978eaf24ca13740f687c5036e405209bc95d026300442ae814d01863ccc05040cf81861274039408f81fe05a40804011800e3804008808f019e38ba047c08f002300440038e010186370c098842108363abc09b881b09923af209bceab1d66001c700873d0f6248bc75e4131852238bc061813100e63af40e58998826300447598e2f1346152475e4011818600444f9813880230044755842d00a33c0c274401189d212fc028842501be053402280071c02030c6e180e50252))) (q (q (ReplayFast.packedGroup 6 0x1e54026908b230e01b401080bc805f1ae405986bb005e05f64ff8a8307522baa017c6b91e5637a485786bb1b0a05f40178009031e065c04f89e3031a287a0cbca3d031a2a720c7ca5b1776063631793aa82fb288454f809f1779006e35d825b1f5e006a0bcc6bb02f23ebc54141798d7605e4149801b803601320bcc1790d762e1c35c8b8315d61a8c7d78a8302fa2e14317809a82fb16d42fd8cd30d2a07fc3fd8687104e152c0dd41798d760b0a0b6c12f029e000202cc1ff0c4a01620b5c053115e00020b4c1952115050e0a18285155104ce0c38132808b128c022408b8946022a018c4a30061014e251805282cb128c1af416389463f9a04cc4a30131054625187a8829f128c1bd414b894625020a4c4a30afd051e25184d08287128c57b414189462a3a09fc4a3177d04f625189ac8277128c551413789462daa09ac4a31759030677180c11b1d04c6251837881fb4b9c07b406f92c20b9c1bb84930d3201bc35480fd0bba178c3f340fd8d9615641b085d91e4501be4b082e706ee124c34c806f210203f435b81310fce15c419941318bf6176c25d8baa81fb0b9c58f85710d661b3c4c6406f92c20b9c1bb84930d3203f459286af0cde01bc0fc40fd92c2212c07e8a37051e1192097c4a3073104b681590ff0ad9017e251805e8123128c595837d171101fe251809100fd04a625185a0803f128c00f41278a8e168a091d2050db9046632f8a46809b0b64026400b80160ae201bc63b006d044e6f38d5e821b075c1dd81039d863b1c2a38e34820314ac77740939eb21ae404940bd817a3a9a07fcbbd176e2cf40818afc81fb008423240fb9eee05641d6800481ef41cc33c405f86f2017a07ac3a701ea1b6472440f58312060c6f740f382c60002078c02322ba1812071d1b907de12640ab8076809b013400640e185da4afc0f2831b045a0e7a06fc02112ad036618490af03b1011e0238df91bf6130c6fb40d7876a0012066c01306060c9a057c3af0619025600184e88127409431d8025015611ac2e085c480eb03d403a4085865a04b4049405d8c7e16ca025c08500ba0bac025865d240a0c7417b924280bb017490280858096034a02ec2eb063a035402e862f266e0d5404d8dfe80bb0bac18e80d500ba422c8df8dff06a901760ac85eb0781012e0ac800500ba012c07881b908fe0faa02ec0df1e8a045c314404b9ef6056404a84e105d63d740258085015e0f047b8837f01c2017406b80d9073d02560ac82530782012c04a83550cb502560ac9259009605647b88253024603da03ac0e9007a08cc18e404b81c603341b6811b05d6004c02586bd04a6093403a814f01f618a418d8145012a03ca07dc11b0d7a01d403d8013029644946f280f38faa492424d935c819b038c0798147029605041298123019903ce07980e304a6048c314813d028a03de348800481e74244071c15908a60bac03d80850c6634c41cf80d901e604f407140f38c660c740a080e381c2138415e40e181120c0427140d99eba0a940e68f2d102605840fa408585d602143c240cd82721942042c149010a0bac0a480cd01b21f5411d85ba81b3006c0ac845305d6035c0a480cd02b210943198253057a0fac240850e81af08b4114831a819b033406ac2371011034e30286dd1331025607091b080bf0e54000404f80be26ba022c2630089004627b802500ed00164fe80d31402038c0278a0d000a1844291895d110642fc28c89eb01f63c0c6ec852913fd00160278a0d01c6034c50089fd1416257400289fb09ca189c00889ff09323c0c04a882f038a1bb435184f702320ab44f540959416145c34990c9226e19344f08371008a475450140118a2e1a4c2ca86af1f0a035442086210e0a058c89b400581a6280450589fd0a2e038c00881ad140a0014503822b141100162f5800501290046505804f141a038c0698a0113fa27fc2238a070c6211fc04d85eb203a02540088488809f03644fe80d301c6013c4fd8a012156148c4ff81d109d2257429385191dd5013e0a880d7140e3ebc02740e393ee063c4fe40d381a6283407180d993fa27b406c89f70206282206cd081140a3ebc322801b140e282c50480d90d0d013e16c804e81c7034c27c8a0c81a7128c0694069a0e601a2069c9fd14161bac349907313fe034c06cc51d12b9035e504862f0dfe27f431781210369034e5068a09097e034c27481111401034e5068a0b0d5e12fc06b80d30a6627ec034c51f0c1a3f8c51d847908fa1114961808701ee0f74237806924c209448fa40d7941213c450185fd211a19b441a88d30f96035c50340d381a628343578a0b141203544fe80d78aae1a3a06ac7c70f96071441a907c81a728345058a0703f6240a068c6190e45033e3218722817f0cac0b48734814f088c0c580a680bb17a42e6404f91f2003201dc00d000202ec06781951a36034406b8199049a070c0df814d01a618d40a886f726a6038c30a812f1e72082c09389c124ce18a492c85ef06b2096c7f1804f093e079c2e983df017e017401d80d511b6066c73740d59756163479340d1849a02ec06781950386035c0df814d01a63ce47b080d081a71074233856281a302ec06b80cf138206540cc9267038618541e085c9059217bc7a181bf029a346c92c824d1e72003400086290bde3f8c02784a5093e079c2e983df062a) (ReplayFast.packedGroup 6 0x11c02283b9206e01b2023c02f0082067c00f8120805f01049a6804100da00bc022c47502ca258403783748083010406f847503be2afc1b9816515ea212c1d68b35008a0c7c0498b930a620164050815b0099011655f816515ea01145c9807300b101160d28abe808305cc1b9847502ca08fc0d4831f00821e3c839804700da124c7c284f10a66210c3e987e50996096436183e100fa16bc34e907080830dcc18f862702ca115428b87730402210402987050c9a255c06f8041010601120d4c37308ea05940498b8f01be077c2988b8d034e255a0d2c16520e601b47c288410e0a4dfc4ab419f81fa007e321801e806f09ac01b408b811600da02ac055006d023e0478036818f190c063404b809600da0bfc17f006d00563218014833b0d4401b419b8a0200da0ccc64304c9065e321872881a3190c068418f853a00da0c6c341006d061638980368243048401b416182c200da0bac64323b105be2b9803682b7142c01b41438c864a4a0a0c64321d904ee37d8036826b3dec01b41339fc200da092cf99006d045e32185d2821f18cc01b40fd8c5e00da07bc609006d03be303803681af190c24740cb8c860b6205fc2d5006d02f632185d4816f190c2e540b3890600da057c655006d025e32e8036808f025c06f80470125025e06f831f0852077c04f83730782025a04fc69f0772026e00d8fa9003d025e05b85b0812741cc036837301be077c049853708520f040578ec6812705942bc80ca80fb2aec578833d174901ce1c18956809b05941c08a55067a050a00fcfaf02b2007c4b88073012601cc00f89710036025c0ac804d006e001454089a502de20e45418743093213dc0ba8a6280e7026c00f897102b200dc34f807d01ee03f428f80728137007c5424097803e0502026cfaf006e145400f815912e2013434f807d01ee03f4039c3650076045c04d404d870e169409d401f82b202f400f80970526001400d86fd0a1223640c2401f812e056400d80bf0026049427b804d1eb200dc0048293003e02cc00682c701ae027c2508d9500e614d452640d7806e0bac1498b5f128e2b9c1c480e1021e12ac1fa40bf809a006c7ac8037012e00241498159003e0d3c05f81651afa027c09b40bf817e032e21180d6817f0a4c01b809700121814059869f06ca00ea059c037001205649738604812f41cc19290250526006c9a6815b06d623640e189990b7200141a581b909b2475c39186dc8127069c00240838a322112040c189026501f628f807c80e70e240404047817a011a034c177017d00de01b8b7680b333d495a4037806e01a41ac813500b2145c0418baf135208140398af2810726a402c813500d245ac54583590a2e1a4c102808315e501a63338037800a00dc0bb80590a7a070c155403781262ccc0348b85026a016428b85310a5e2ebc5b3922707361d9c52989a9099a08f401b409386b201a45c2817700b212642c680cb055501a602c8177139e04d402c84ef0a56145c2aa87eb0fa6025c5794059831e2e1402c818d00d20d642c68baf026a1a4c35789a90a3a442c02c83590b1a2ebc09a85d70c0217f43768a5317362104191870526fe2af2034caf303c22ccc0c7818d026a0a3c5c2402d8a3e01a401640599722063c0c68177026a01644df851d01260d647d780bd0b1a2a745dd809f0a3e02dc6c84093831e01645a6868115e501665c880590c7a03ba02cc0b303c206340bb813515e60a3c53a809321022d0402c8b308167063405e801b1f5e41fc059418fa0e62e420c6c9a9000a03745c84185838606e20c0ce291d4a060451f8d7c801710cc005417d947e02ea0bcd2690021049e34d81270a9d05c677885471ded057601982b314e614a4536412f9d8e36540c28e14825b04b4839933a825b0534243410184ea02c2077c69d0df1039e28d837d00e5037629e80e681af04bc00040bd80363d62050c1e9134901f678180090ac5012603e8b30808f0ee434f4035802600d2017c01b0df9007e28f812c8037007c017801b0c0a156c7ec401f805e422400dc0a1076a0ecc37b802f00361ae435d867d2202007c92c8d1b214201241b285e1017a0b3c6d180dd07fa0b04248804706520c7a05ec02f090a007a024c56100920b3a00fc0bd01420ecc2f08365076a1aec880801b0d72000492c92e7041e003401d801f02ba0e1451c80ef148502f606b80a081672bcc5458ba300b22d9a050cfaf0d7605642848005245602dc34880a106721ae47cc925925ce083c00680330436299a050d22b0d763ebc0ac8509016e001434892ed1d2a35f40c28dfc805f26640ac801b005e0284059802f003613cc57a40b39312070c2c189ec8143056435d8f1f1b9a00240178b5915e63e641d9864113d900be00d80a109e61aec059815909d200ba059c01b01421aec0ac84f30386001429581a702e102860ac89ab0036070c504852b20cd026e93280a0809b0564002402f8202257200dc17900361aec5bf401b9f5e1aec01786f70036293404d86bb0d72006c526804d05862bac5c18b87170a1a242fd80090b524b5430282c500da0e2401d404d8d762a0a017c01b0d7648ac017817d016e013451e89e320f2296a026c6bb21160d3c0368e94805f00bc35c86bb0f2a0134845834f00da0084731898b12e207fc4de402fa456006c35c86bb0ce242bc38f8de9005e)) (q (ReplayFast.packedGroup 6 0xc4200ec01d1332004436e804d02a605ac47291e302064d3401480e309be360c0eb401d802e266400886dd009a10b40a9817702d6068c022909b009e45ac00e404f93321b740bb81a3008a01b4014404d8022005c4cc86dd086a049c720804d085a1674125404d8cae170a008c017001248140268435002238f46e9824101e5013604a85f68023005c21a8010803b0434840801d016e236c725404783ae0eec1cb84351ee500e606d80310ca5005e0288016806f11a401540358b1203aa014c0cf0209009e00f8130803b02dc46d8170803303dc0cd8f1100f9003e04b800d018e29e43ac81c1098a0212004c019001211c4007801193321b74859924313321b7427481570932481400380210a2a004400e8115079e10e42fb401d89d2054c0ab8499244642cc902800700420254077801d26aa046c275867d0d7a02c492480af012e043c13a82d6803b126409580f9011e21e495f92628023266436e84e902ae001c01081590932135c20d807707e60f244cc86dd000e017c30a909b088600442f38147013209e40a44011a1661dac04a8036801f0064003800908e200142888999034e1b7409184e9244600bc0098035004e135c8f0800f002200741b3808904ce011a013c0050e16271a00ec005000e05e404380890af900660e18195004e001c0e1802105ea00748b69163133205dc238815900be18544f8806100522b5c2219175018600642a28e151bbe00e483482ae8033096c2388eef1d8638440608dd71b1e3b3c00c845108161cf40539153001a09dc72a4029a4c241bc020849116bd009e0e1918b0052009c033403d8a4e14b430e402b967a04fc57e80e7178100762389221003a001c0e1802103220096933911b065100760e181590322499c572911b09c6185499d8055092a2a94221400988e200ec004899908e600740e181952699007601d801f1332001c00e86dd0482179c593837d026d002601d800908e2007400f8007133211cc08f80ff004a00140d3852b2145009600f80ff001245ac069908105fa27c41e39173032a01040158540803b00748b8804d007a00ec018801f004a02240b580a300263cf4055858515c9013601d8031003e1aec24c8089009900f68b8803b0062007c00e851300c600940448ac5014605ac0748adf0c76004c03a803d1e7a016c9208271219e07d200ec67b1eb1001e09e8007005a268a003c04f00a6001429881e1003a001c0ad899d02c23ec44b8400780a6001c02780050a622684357828910821c144b5860100e1001e02786eb20e6268c09489ab0516001c0ac896b000a071c300807a809f007401d89ae803b04f4016801d1342268c0278447133d013e0f0801f135d007609e801d135e17ec83989a3009e21043828070809f013c4c486b101f5013e00e9073134626bc4cf8129009e19a44c4401d8bf641cc4d19037003e4d344b8816b13260e6c00e824305c60d8c3cb883b00e31ff44cf40418082042c70584c51db101be000804b029d00b6038815920e601bc016800522020f1c039807106d60d94037802f24ce0ca2039c12f03de01e46c24071805a01bc29e907303c202741e39101000a01cc34f900700e101e60c38e0680e701bc29e907303c2027492c90a100be018c01683c702d60ef41dc8f4f06ba4204106929f0cfa499c080832880df41cc039802d00de19ac81e83eb00f23f8c28f80ed07961102039c06f000a06e4284851f00d629442b3402d805a01be06e805382b2078201fc5af062e052a01dc0fd007e1be409a809b210219f401d86051366272c9218053013e4814031802502d60834567831d031a2b9481e807280a700fc04d813500dd00ee01f813500a6091c01d4053807e026c0129267013e03f437c867d2102018c92c8d1b02d608340298329031a2b941e38073817e4a7a02ad2672676054201fc125054e03f437c803f133204d4039808101fa048428886b90dba020c03f815702a6015421680b302d60ff41e780f902aa073c0458a65229e041a041c9990b02001436e852b037202940854081854e266401f859e80e704d4455404d802205aa01fc0fd1f4a13a2017c02f02d500ee04d81e0805f05b4003c159007e00ec040800700e600bc1a78005031237f2003c081007600bc1a7803f009a00140038083030638a2041c03b007e01ca026c005009a008c0418e211aed020e0c581831ab50136046818b0312353a01fc03b217e00fc0d0804c807f024c0ac8083000a00ec570834f005e268c0e18d7b0a12457401f80a1030202ea050c4990ba1024e01d834f005e0084002809303862b8402681091af614248ae84991332174401f409380760084041c00500760d3c0178081009a03c46be81871bf9020601d802f069e3a92026c365093a05f201dc389009a05a401d89b71d2e0514314403b871200ec026407d81ee00da026c3890096020c1268f5d00fa0ec405d8005093a06e4026808081070e2402582eb049a3d7406a8a3f01020ec40a081430cb5020600281b922422394314407d803e207a03dc5310b9d01ce017815e80df091c0f0406d8af20eea02cc0c501923482029d07321020fea026c07b1ee1011e02680470b250136089817a808f02040c1818b1a9901160028045008e056406581190019011e00283b100bd01161ac805e80830f843309165021500be06f802f0082) (ReplayFast.packedGroup 5 0x700020024001802100760012001c00302b20024002800300360024000804b06ca04ea004c02d000605640e14003800200ec001816b000200240a689f3005a45b42c48f5f22b2006402f40098006499c0168003004605ac17a800100c2070c2c4933b00be05dc0ca813303ae0ffc7638dc91d863a5470380331cce13140728069043210ac1a440038002000c016899900be00240b7810c80134814001802d1332002c0048f03000600b44cc8001001604e4004805f02d6004c023843502fe061418381eb03e24ec4630400b80be00040ed8123033a011a004c003005a0e8c02f8001133200144ef813902a201ac0b78046800b00241de802d133200140d38e35200e0026000800b00120004005836500dd002e017800100960da4002852501ea063c05a400982de0f02001c03b000300b4004800313320004120801f02d6070c8b6858915ca00c48b59081032e45cc08b800d0ad20c5c2cc8a5e800300241538003003e002c04c80008017000400180090022003c4cc800b026e00542938003003e4d3404840158006007c0b58fd3007e002400a8ef68017000c00f837d164e000c7e9800a802300c40e1400f804e000a005c003003e266428d837d0091000e0048003001603447af400b8012005c0058193001e499c0ac8999032a06440bb80112676054401a801c80230024001800b002e05649148010801f003c005401d857615040ae4017801600240c880030042276499d916d13e6065c88d84e3065202c422f826f001f056402f400380160564004800322da003a001c00b0012064c0ca8191004205dc8b7812d239e000c02f858922b2373402b80e10172075c1048770801f2664005800903260644008800f0922138c0208036802326640058009032200840008099028e04440128090801f002c004819100220f348a283c913324cec061819500420bd40bb8ae50b12426c05e800f02c609f422140119332002c00481930ede06540c8802100260bd40bb8f9d08d645cc2f886370022127c1f783c90d7e05d406680b7001e030a008c00922e6002c0ab81950322008417a817700ce019406c80c3002a003a005c1c3001326640058009003e00140b3837280170564004c999002e004400281a7001200740dc800b01e900760088017133200140d38009003a3dc481d80cf08660172004c0091c79007600280db0c5a14947b88509078640940674011933200740d0802900221b74081803903ad00a600e916b015a02a400880431332005c36e8435033210cc06b84e3008210b41518427170e00ac0068059007a39247778ef71da23b7408e842b044a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26258 : (runProg 6 (evenMask 217) (s26258,get4 s26258 0) p26258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s26258 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R (R Z4984 u32 32) u96 96),Z938,Z938⟩,⟨Z1818,(R Z5850 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4196 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨Z2064,(R (R Z6346 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u121 Z2943 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R (R (R Z4458 u32 32) u96 96) u124 124),Z464,Z464⟩,⟨Z1311,(R (R Z5461 u91 91) u124 124),Z1311,Z1311⟩,⟨Z2267,Z6716,Z2267,Z2267⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z714,(R Z4794 u78 78),Z714,Z714⟩,⟨Z1518,(R (R Z5619 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2582,(R (R Z7000 u64 64) u128 128),Z2582,Z2582⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5026 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5990,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z7435,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,Z4278,Z302,Z302⟩,⟨Z1157,(R Z5295 u124 124),Z1157,Z1157⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6450,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7724 u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4567 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,(R (R Z5503 u91 91) u124 124),Z1339,Z1339⟩,⟨(R u109 Z2377 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3382⟩,⟨⟨(R u77 Z745 77),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1566,(R (R Z5642 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6126,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2857,(R (R Z7482 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z341 4),(R Z4354 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R (R Z5350 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2191,Z6526,Z2191,Z2191⟩,⟨Z3072,(R (R Z7786 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨Z2456,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2456,Z2456⟩,Z3430⟩,⟨⟨(R Z806 u78 78),(R (R Z4873 u78 78) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5724,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2681,Z7135,Z2681,Z2681⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4068,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R Z5187 u124 124),Z1090,Z1090⟩,⟨Z2010,(R Z6222 u111 111),Z2010,Z2010⟩,⟨(R u57 Z2914 57),Z7586,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4412 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),(R Z5425 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2236 u111 111),(R (R Z6650 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7834 u111 111),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4741 u78 78) u106 106),Z663,Z663⟩,⟨(R Z1472 u13 13),(R (R Z5601 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩,Z3505⟩,⟨⟨Z887,(R (R Z4908 u32 32) u96 96),Z887,Z887⟩,⟨Z1765,(R (R Z5776 u106 106) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4988 u32 32) u96 96) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5860 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2783 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4212,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1124,(R (R Z5242 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u102 Z2072 102),Z6362,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2947 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4462 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1325,Z1325⟩,⟨(R (R Z2291 u106 106) u124 124),Z6733,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3337⟩,⟨⟨Z724,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z724,Z724⟩,⟨Z1531,(R (R Z5623 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2606,(R (R Z7021 u64 64) u128 128),Z2606,Z2606⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5042,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6022,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z315,(R Z4303 u124 124),Z315,Z315⟩,⟨Z1162,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1162,Z1162⟩,⟨Z2141,Z6474,Z2141,Z2141⟩,⟨(R u57 Z3002 57),(R (R Z7740 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4584 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1344,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2407,Z6829,Z2407,Z2407⟩,Z3388⟩,⟨⟨Z765,(R (R (R Z4834 u32 32) u78 78) u96 96),Z765,Z765⟩,⟨Z1570,(R (R Z5646 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2661,(R (R Z7081 u64 64) u128 128),Z2661,Z2661⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4370 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1189,(R Z5376 u106 106),Z1189,Z1189⟩,⟨Z2207,Z6562,Z2207,Z2207⟩,⟨(R Z3078 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4690,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,(R Z5549 u106 106),Z1418,Z1418⟩,⟨Z2463,(R Z6898 u111 111),Z2463,Z2463⟩,Z3469⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4888 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R (R Z7144 u64 64) u128 128),Z2693,Z2693⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4072 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5211 u91 91),Z1103,Z1103⟩,⟨(R (R Z2025 u101 101) u111 111),Z6298,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),(R (R Z6669 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3209 u125 125),(R (R Z7842 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z667,(R (R Z4748 u78 78) u124 124),Z667,Z667⟩,⟨(R u77 Z1481 77),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3540⟩,⟨⟨Z899,(R Z4934 u124 124),Z899,Z899⟩,⟨Z1788,Z5798,Z1788,Z1788⟩,⟨(R u117 Z2737 117),Z7197,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),Z5006,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5954,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7286 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z250 u38 38),Z4240,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1128,(R (R Z5246 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z7701,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z514,(R (R Z4468 u32 32) u96 96),Z514,Z514⟩,⟨Z1330,(R Z5477 u91 91),Z1330,Z1330⟩,⟨(R u109 (R u77 Z2328 77) 109),Z6740,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,Z3353⟩,⟨⟨(R u77 Z732 77),(R (R Z4812 u78 78) u91 91),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5634 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2610,(R Z7031 u111 111),Z2610,Z2610⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1963 102),Z6058,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2835 117),Z7457,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z329,(R (R (R Z4319 u32 32) u91 91) u96 96),Z329,Z329⟩,⟨Z1166,(R (R Z5341 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2149,Z6494,Z2149,Z2149⟩,⟨(R u57 Z3012 57),(R Z7756 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4600,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5516 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2411,Z6852,Z2411,Z2411⟩,Z3415⟩,⟨⟨Z780,(R Z4857 u78 78),Z780,Z780⟩,⟨Z1593,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1593,Z1593⟩,⟨Z2667,Z7096,Z2667,Z2667⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3982 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z6178,Z1986,Z1986⟩,⟨Z2901,(R (R Z7521 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),Z4380,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z5403,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2215,Z6578,Z2215,Z2215⟩,⟨Z3158,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z637 77),Z4714,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5558,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2472,Z6907,Z2472,Z2472⟩,Z3475⟩,⟨⟨(R u65 Z845 65),(R Z4894 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5757 u106 106),Z1712,Z1712⟩,⟨(R Z2716 u124 124),(R Z7160 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4108,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R Z5220 u91 91),Z1108,Z1108⟩,⟨Z2030,Z6314,Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z7639,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4436 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R (R Z6685 u64 64) u128 128),Z2245,Z2245⟩,⟨(R Z3234 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z671,(R (R (R Z4771 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1500,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6976,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨Z908,(R (R Z4956 u91 91) u106 106),Z908,Z908⟩,⟨Z1803,(R Z5811 u124 124),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5014 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5974,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R (R Z4262 u32 32) u96 96),Z281,Z281⟩,⟨Z1137,(R Z5271 u106 106),Z1137,Z1137⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6426,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2956 57),(R Z7715 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z523,(R Z4543 u124 124),Z523,Z523⟩,⟨Z1335,(R Z5494 u91 91),Z1335,Z1335⟩,⟨Z2361,Z6782,Z2361,Z2361⟩,Z3373⟩,⟨⟨Z737,(R Z4824 u78 78),Z737,Z737⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2634,Z7038,Z2634,Z2634⟩,Z3599⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1968 102),Z6110,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2845 117),(R Z7471 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R (R Z4332 u91 91) u106 106),Z334,Z334⟩,⟨Z1175,(R (R Z5346 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2159,Z6510,Z2159,Z2159⟩,⟨(R u121 Z3036 121),Z7764,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4612 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R Z5520 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2421,(R (R Z6873 u64 64) u128 128),Z2421,Z2421⟩,Z3424⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5714 u106 106) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2677,Z7120,Z2677,Z2677⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,(R (R Z5126 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2001,Z6206,Z2001,Z2001⟩,⟨Z2908,Z7567,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z372 68),Z4398,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4727 u124 124),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R Z2480 u64 64),Z6934,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3495⟩,⟨⟨Z859,(R Z4899 u78 78),Z859,Z859⟩,⟨Z1736,(R (R Z5771 u106 106) u124 124),Z1736,Z1736⟩,⟨(R u53 Z2722 53),(R Z7167 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4138 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R Z5225 u106 106),Z1115,Z1115⟩,⟨(R Z2053 u38 38),Z6330,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,(R (R Z4446 u32 32) u96 96),Z440,Z440⟩,⟨Z1300,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2258,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2258,Z2258⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z710,(R (R Z4784 u78 78) u91 91),Z710,Z710⟩,⟨Z1508,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6988,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3564⟩,⟨⟨Z915,(R Z4976 u124 124),Z915,Z915⟩,⟨Z1814,Z5839,Z1814,Z1814⟩,⟨(R u53 Z2754 53),Z7243,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4985 u32 32) u96 96),Z940,Z940⟩,⟨(R u4 Z1822 4),Z5852,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2780 117),Z7260,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4198,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,(R (R Z5238 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u102 Z2068 102),Z6350,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2944 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1315,(R (R Z5464 u91 91) u106 106),Z1315,Z1315⟩,⟨Z2273,Z6719,Z2273,Z2273⟩,Z3317⟩,⟨⟨Z715,(R Z4795 u78 78),Z715,Z715⟩,⟨Z1519,(R (R Z5620 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2585,(R Z7006 u111 111),Z2585,Z2585⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5038,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z6002,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z7438,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z303,Z4290,Z303,Z303⟩,⟨Z1158,Z5296,Z1158,Z1158⟩,⟨Z2137,Z6462,Z2137,Z2137⟩,⟨Z2999,(R (R Z7726 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),(R Z4576 u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1340,(R (R Z5506 u91 91) u124 124),Z1340,Z1340⟩,⟨(R u109 (R u102 Z2382 102) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3384⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1567,(R (R Z5643 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2649,Z7073,Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6127,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2859,(R Z7483 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4358 u91 91) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R (R Z5351 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2194,(R (R Z6529 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4682 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R Z5539 u124 124),Z1409,Z1409⟩,⟨Z2458,(R (R Z6883 u64 64) u128 128),Z2458,Z2458⟩,Z3456⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4875 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1605 u91 91),(R Z5735 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2683,(R (R Z7136 u64 64) u128 128),Z2683,Z2683⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4069 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R (R Z5195 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2013,Z6226,Z2013,Z2013⟩,⟨(R u57 Z2918 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨Z1235,(R (R Z5428 u91 91) u124 124),Z1235,Z1235⟩,⟨(R Z2237 u111 111),Z6654,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7836 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z664,(R Z4742 u78 78),Z664,Z664⟩,⟨(R Z1473 u13 13),(R (R Z5602 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6941,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3531⟩,⟨⟨Z888,Z4912,Z888,Z888⟩,⟨Z1771,(R (R Z5780 u106 106) u124 124),Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z7191,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R (R Z4989 u32 32) u96 96),Z966,Z966⟩,⟨(R u4 Z1831 4),Z5864,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4214 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z5243 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2073,Z6374,Z2073,Z2073⟩,⟨(R u57 Z2948 57),Z7692,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4463 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,(R (R Z5471 u91 91) u106 106),Z1326,Z1326⟩,⟨(R (R Z2292 u106 106) u124 124),Z6734,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3341⟩,⟨⟨Z725,(R (R Z4804 u78 78) u91 91),Z725,Z725⟩,⟨Z1533,(R (R Z5624 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2607,(R (R Z7026 u64 64) u128 128),Z2607,Z2607⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5043,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z6026 u64 64) u128 128),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u53 Z2822 53),(R Z7450 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z316,(R Z4314 u91 91),Z316,Z316⟩,⟨Z1163,(R (R Z5317 u91 91) u106 106),Z1163,Z1163⟩,⟨Z2143,Z6478,Z2143,Z2143⟩,⟨(R u57 Z3003 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4588 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R (R Z5512 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2408,(R (R Z6838 u64 64) u128 128),Z2408,Z2408⟩,Z3390⟩,⟨⟨Z767,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z767,Z767⟩,⟨Z1571,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1571,Z1571⟩,⟨Z2662,Z7087,Z2662,Z2662⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3915 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1978,Z6162,Z1978,Z1978⟩,⟨(R Z2883 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4372 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1192,(R (R Z5379 u106 106) u124 124),Z1192,Z1192⟩,⟨Z2210,(R (R Z6565 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7802 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4692,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),Z5553,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2465,(R (R Z6900 u64 64) u128 128),Z2465,Z2465⟩,Z3470⟩,⟨⟨(R u1 Z814 1),(R Z4889 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5750 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u124 124),(R (R Z7151 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4080,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z5212 u91 91) u106 106),Z1104,Z1104⟩,⟨(R (R Z2027 u101 101) u111 111),Z6302,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u57 Z2927 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u111 111),(R (R Z6670 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,(R Z7843 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z668,(R (R (R Z4755 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨(R u77 Z1485 77),(R (R Z5606 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3542⟩,⟨⟨Z901,(R (R Z4939 u32 32) u96 96),Z901,Z901⟩,⟨Z1789,(R Z5799 u124 124),Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z7198,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,Z5007,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5958,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2788 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4252,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1129,(R Z5258 u106 106),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z7702 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z515,(R Z4516 u106 106),Z515,Z515⟩,⟨Z1331,(R (R Z5478 u91 91) u124 124),Z1331,Z1331⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R Z6747 u64 64) u128 128),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3355⟩,⟨⟨(R u77 Z733 77),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5635 u32 32) u96 96) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R (R Z7033 u64 64) u128 128),Z2611,Z2611⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5052,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1964 102),Z6078,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 Z2836 117),(R Z7458 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z330,(R (R (R Z4320 u32 32) u91 91) u96 96),Z330,Z330⟩,⟨Z1169,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1169,Z1169⟩,⟨Z2151,Z6498,Z2151,Z2151⟩,⟨(R u57 Z3013 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4602,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1362,(R (R Z5517 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2418,(R Z6853 u111 111),Z2418,Z2418⟩,Z3417⟩,⟨⟨(R Z781 u32 32),(R (R Z4861 u78 78) u106 106),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1594,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1594,Z1594⟩,⟨Z2668,(R (R Z7117 u64 64) u128 128),Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3986 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1988,Z6182,Z1988,Z1988⟩,⟨Z2904,(R (R Z7530 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),(R Z4382 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),Z5404,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2217,(R (R Z6598 u64 64) u128 128),Z2217,Z2217⟩,⟨(R Z3179 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4716,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5569 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2475 u64 64),Z6910,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3488⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R (R Z5758 u106 106) u124 124),Z1726,Z1726⟩,⟨(R Z2717 u124 124),(R (R Z7162 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4116,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1110,(R Z5221 u91 91),Z1110,Z1110⟩,⟨Z2038,Z6318,Z2038,Z2038⟩,⟨(R u121 Z2932 121),Z7641,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4442 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2248,(R (R Z6686 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3235 u64 64),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z672,(R (R Z4774 u78 78) u106 106),Z672,Z672⟩,⟨Z1505,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3548⟩,⟨⟨Z911,(R Z4961 u91 91),Z911,Z911⟩,⟨Z1805,(R Z5814 u124 124),Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5023,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5978,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z7428,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z289,Z4270,Z289,Z289⟩,⟨Z1146,Z5280,Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6430,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z7718,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z526,(R Z4556 u106 106),Z526,Z526⟩,⟨Z1336,(R Z5495 u91 91),Z1336,Z1336⟩,⟨Z2364,Z6784,Z2364,Z2364⟩,Z3375⟩,⟨⟨Z739,(R Z4825 u78 78),Z739,Z739⟩,⟨Z1553,(R (R Z5639 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5063 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1969 102),Z6114,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2846 117),(R Z7476 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4333 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z5347 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2161,Z6514,Z2161,Z2161⟩,⟨(R u121 Z3037 121),(R (R Z7765 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4616,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R Z5532 u106 106),Z1396,Z1396⟩,⟨(R Z2423 u45 45),(R Z6875 u111 111),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3425⟩,⟨⟨Z791,(R (R Z4867 u78 78) u106 106),Z791,Z791⟩,⟨(R (R Z1601 u91 91) u96 96),Z5721,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2678,Z7124,Z2678,Z2678⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5139,Z1076,Z1076⟩,⟨Z2002,Z6210,Z2002,Z2002⟩,⟨(R Z2909 u128 128),Z7576,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4406,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R Z5420 u91 91),Z1231,Z1231⟩,⟨Z2225,(R (R Z6626 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3183,(R (R Z7829 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4732,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1469,(R Z5584 u124 124),Z1469,Z1469⟩,⟨Z2491,Z6935,Z2491,Z2491⟩,Z3498⟩,⟨⟨Z864,(R Z4900 u78 78),Z864,Z864⟩,⟨(R u102 Z1744 102),(R Z5772 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2723 53),Z7168,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4140 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,Z5229,Z1116,Z1116⟩,⟨(R Z2056 u38 38),(R Z6338 u111 111),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,(R (R Z4450 u32 32) u96 96),Z459,Z459⟩,⟨Z1302,(R (R Z5454 u91 91) u106 106),Z1302,Z1302⟩,⟨Z2259,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2259,Z2259⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z711,(R (R (R Z4786 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨Z1509,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2560,(R Z6989 u111 111),Z2560,Z2560⟩,Z3566⟩,⟨⟨Z917,(R (R Z4980 u32 32) u96 96),Z917,Z917⟩,⟨Z1815,Z5843,Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R Z7245 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4986 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5854 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2781 117),Z7261,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4202 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R (R Z5240 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u102 Z2070 102),Z6354,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7684 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1317,(R (R Z5467 u91 91) u106 106),Z1317,Z1317⟩,⟨(R (R Z2289 u106 106) u124 124),Z6727,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3331⟩,⟨⟨Z722,(R (R Z4796 u78 78) u124 124),Z722,Z722⟩,⟨Z1520,(R (R Z5621 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2600,(R (R Z7008 u64 64) u128 128),Z2600,Z2600⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5039 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z7439,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4294,Z304,Z304⟩,⟨Z1160,(R Z5307 u124 124),Z1160,Z1160⟩,⟨Z2138,Z6466,Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4579 u106 106) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1342,(R (R Z5507 u91 91) u124 124),Z1342,Z1342⟩,⟨(R u102 Z2388 102),Z6823,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3385⟩,⟨⟨Z758,(R (R (R Z4832 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1568,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1568,Z1568⟩,⟨Z2659,(R Z7079 u111 111),Z2659,Z2659⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5099 u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6130,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2878,Z7484,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R Z4363 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5369,Z1182,Z1182⟩,⟨Z2196,(R (R Z6530 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R Z7791 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4683 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,(R Z5542 u106 106),Z1410,Z1410⟩,⟨Z2459,Z6886,Z2459,Z2459⟩,Z3460⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4883 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z5745,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2689,Z7141,Z2689,Z2689⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4070 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z5198 u106 106),Z1098,Z1098⟩,⟨Z2022,(R (R Z6230 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u57 Z2920 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4426 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5429 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),(R Z6662 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7839 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z665,(R Z4745 u78 78),Z665,Z665⟩,⟨(R u77 Z1476 77),(R (R Z5603 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2502 u111 111),Z6942,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3534⟩,⟨⟨Z895,(R (R Z4924 u32 32) u96 96),Z895,Z895⟩,⟨Z1782,(R (R Z5783 u106 106) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z7192,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R Z4990 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5866 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7282 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4216 u106 106),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1126,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1126,Z1126⟩,⟨Z2076,Z6378,Z2076,Z2076⟩,⟨(R u57 Z2949 57),(R Z7694 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z493,(R (R Z4464 u32 32) u96 96),Z493,Z493⟩,⟨Z1328,(R Z5475 u91 91),Z1328,Z1328⟩,⟨(R Z2293 u124 124),Z6737,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3351⟩,⟨⟨(R Z727 u13 13),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z727 u13 13),(R Z727 u13 13)⟩,⟨Z1535,(R (R Z5632 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2608,(R Z7028 u111 111),Z2608,Z2608⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z5044 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1961 102),Z6042,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2833 117),Z7451,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z327,(R (R (R Z4317 u32 32) u91 91) u96 96),Z327,Z327⟩,⟨Z1164,(R (R Z5327 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2145,(R Z6482 u111 111),Z2145,Z2145⟩,⟨(R u57 Z3010 57),(R Z7751 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R (R Z5514 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2409,(R Z6845 u111 111),Z2409,Z2409⟩,Z3412⟩,⟨⟨Z773,(R (R (R Z4836 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1572,(R (R Z5648 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2663,Z7091,Z2663,Z2663⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3935 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,(R (R Z6166 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2892,Z7490,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z353 4),Z4378,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R Z5380 u106 106),Z1198,Z1198⟩,⟨Z2212,(R (R Z6566 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7807 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4694,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5555,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2467,Z6902,Z2467,Z2467⟩,Z3471⟩,⟨⟨(R u65 Z840 65),(R Z4890 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5755 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2714 u124 124),(R Z7155 u111 111),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4084 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R Z5213 u91 91),Z1105,Z1105⟩,⟨(R Z2028 u111 111),Z6306,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2928 57),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4433 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6678 u111 111),Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z669,(R (R Z4758 u78 78) u106 106),Z669,Z669⟩,⟨(R u77 Z1487 77),(R (R Z5607 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2506 u128 128),Z6964,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3545⟩,⟨⟨Z903,(R (R (R Z4953 u32 32) u91 91) u96 96),Z903,Z903⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z7199 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z5009 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5962,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4254 u91 91),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1134,Z5263,Z1134,Z1134⟩,⟨(R u57 Z2091 57),Z6406,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2953 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,Z4520,Z517,Z517⟩,⟨Z1332,(R Z5480 u91 91),Z1332,Z1332⟩,⟨Z2348,Z6749,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R u77 Z734 77),(R (R Z4816 u78 78) u106 106),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5636 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2613,Z2613⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5054 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1965 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2843 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z332,(R Z4326 u91 91),Z332,Z332⟩,⟨Z1172,(R (R Z5343 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2154,Z6501,Z2154,Z2154⟩,⟨(R u57 Z3014 57),(R Z7760 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4604,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2419,(R (R Z6855 u64 64) u128 128),Z2419,Z2419⟩,Z3418⟩,⟨⟨(R Z782 u32 32),(R (R Z4863 u78 78) u106 106),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1595,(R (R Z5652 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2671,Z7118,Z2671,Z2671⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3988 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,Z6186,Z1990,Z1990⟩,⟨(R Z2906 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4384 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R Z5405 u124 124),Z1212,Z1212⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u77 Z639 77),Z4720,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5573,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2477 u64 64),Z6912,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3489⟩,⟨⟨(R u65 Z851 65),(R Z4897 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u38 38),(R Z5760 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2718 u124 124),(R Z7164 u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4118,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5222 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2040,Z6322,Z2040,Z2040⟩,⟨(R u121 Z2933 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4443 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1288,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2253,(R (R Z6697 u64 64) u128 128),Z2253,Z2253⟩,⟨Z3237,(R (R Z7851 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z675 u13 13),(R Z4775 u78 78),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1506,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨Z913,(R (R Z4963 u91 91) u124 124),Z913,Z913⟩,⟨Z1808,(R Z5815 u124 124),Z1808,Z1808⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7239,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5024,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5982,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z295,(R Z4274 u106 106),Z295,Z295⟩,⟨Z1151,Z5281,Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R Z7720 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z532,(R Z4562 u106 106),Z532,Z532⟩,⟨Z1337,(R Z5498 u91 91),Z1337,Z1337⟩,⟨Z2367,Z6787,Z2367,Z2367⟩,Z3376⟩,⟨⟨(R u77 Z742 77),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1564,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1564,Z1564⟩,⟨Z2639,(R Z7050 u111 111),Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5064,Z1023,Z1023⟩,⟨(R u102 Z1970 102),Z6122,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2847 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R (R Z5348 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2162,Z6515,Z2162,Z2162⟩,⟨(R u121 Z3039 121),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4651,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,Z5533,Z1398,Z1398⟩,⟨Z2454,(R (R Z6877 u64 64) u128 128),Z2454,Z2454⟩,Z3427⟩,⟨⟨Z793,(R Z4871 u78 78),Z793,Z793⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5722 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2679,(R (R Z7127 u64 64) u128 128),Z2679,Z2679⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,(R Z5162 u124 124),Z1087,Z1087⟩,⟨Z2003,Z6213,Z2003,Z2003⟩,⟨(R Z2910 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4408,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R (R Z5421 u91 91) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,⟨Z3203,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R Z1470 u13 13),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2493,Z6936,Z2493,Z2493⟩,Z3501⟩,⟨⟨Z882,(R (R Z4902 u78 78) u124 124),Z882,Z882⟩,⟨(R u102 Z1750 102),(R Z5773 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2725 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1117,(R Z5232 u124 124),Z1117,Z1117⟩,⟨(R u102 Z2058 102),Z6342,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2938 121),Z7671,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z461,(R (R Z4454 u32 32) u96 96),Z461,Z461⟩,⟨Z1305,(R Z5455 u91 91),Z1305,Z1305⟩,⟨Z2264,(R (R Z6710 u64 64) u128 128),Z2264,Z2264⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z712,(R Z4790 u78 78),Z712,Z712⟩,⟨Z1510,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1510,Z1510⟩,⟨Z2576,(R (R Z6991 u64 64) u128 128),Z2576,Z2576⟩,Z3575⟩,⟨⟨Z924,(R (R (R Z4981 u32 32) u96 96) u106 106),Z924,Z924⟩,⟨Z1816,(R Z5844 u124 124),Z1816,Z1816⟩,⟨(R u53 Z2758 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R (R Z4987 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1827 4),Z5855,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7264 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4204 u32 32) u96 96),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1123,(R (R Z5241 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u102 Z2071 102),Z6358,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2946,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4461 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,(R (R Z5468 u91 91) u106 106),Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R (R Z6730 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3335⟩,⟨⟨Z723,(R Z4797 u78 78),Z723,Z723⟩,⟨(R Z1521 u32 32),(R (R (R Z5622 u32 32) u96 96) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2602,(R (R Z7015 u64 64) u128 128),Z2602,Z2602⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5041,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z6018 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),(R Z7441 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z306,Z4298,Z306,Z306⟩,⟨Z1161,(R Z5313 u91 91),Z1161,Z1161⟩,⟨Z2140,Z6470,Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R (R Z7732 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R (R Z4580 u106 106) u124 124),Z546,Z546⟩,⟨Z1343,(R (R Z5510 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2406,(R (R Z6828 u64 64) u128 128),Z2406,Z2406⟩,Z3386⟩,⟨⟨Z762,(R (R (R Z4833 u32 32) u78 78) u96 96),Z762,Z762⟩,⟨Z1569,(R (R Z5645 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2660,Z7080,Z2660,Z2660⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6142,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2880 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4366 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z5375 u106 106),Z1186,Z1186⟩,⟨Z2198,Z6546,Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4686,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R (R Z5548 u106 106) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2461,Z6897,Z2461,Z2461⟩,Z3465⟩,⟨⟨(R Z809 u96 96),(R (R Z4886 u78 78) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1666 1),(R Z5747 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2690,(R Z7142 u111 111),Z2690,Z2690⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4071 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨(R (R Z2024 u101 101) u111 111),Z6294,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u57 Z2921 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4428 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R (R Z7841 u64 64) u111 111) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z666,(R Z4746 u78 78),Z666,Z666⟩,⟨(R u77 Z1479 77),(R (R Z5604 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6943 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3538⟩,⟨⟨Z897,Z4930,Z897,Z897⟩,⟨Z1787,(R Z5788 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2736 53),Z7193,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),Z5005,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5869 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2786 117),(R Z7284 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z249,Z4220,Z249,Z249⟩,⟨Z1127,(R (R Z5245 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2081,Z6382,Z2081,Z2081⟩,⟨(R u57 Z2950 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,(R (R Z4466 u32 32) u96 96),Z512,Z512⟩,⟨Z1329,(R Z5476 u91 91),Z1329,Z1329⟩,⟨(R (R Z2294 u106 106) u124 124),Z6739,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3352⟩,⟨⟨(R Z729 u13 13),(R (R Z4811 u78 78) u91 91),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1544,(R (R Z5633 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2609,(R (R Z7030 u64 64) u128 128),Z2609,Z2609⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u68 Z1006 68),(R Z5048 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1962 102),Z6054,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2834 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z328,(R (R (R Z4318 u32 32) u91 91) u96 96),Z328,Z328⟩,⟨Z1165,Z5336,Z1165,Z1165⟩,⟨Z2147,(R (R Z6490 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u57 Z3011 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4599,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5515 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2410,(R (R Z6847 u64 64) u128 128),Z2410,Z2410⟩,Z3413⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1573,(R (R Z5649 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2666,(R (R Z7094 u64 64) u128 128),Z2666,Z2666⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3963 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z6174,Z1984,Z1984⟩,⟨Z2895,(R (R Z7511 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z361 68),Z4379,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),Z5388,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,(R (R Z6567 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7811 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5556 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2469,Z6906,Z2469,Z2469⟩,Z3472⟩,⟨⟨(R u65 Z843 65),(R (R Z4891 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u101 101),(R Z5756 u106 106),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2715,(R (R Z7157 u64 64) u128 128),Z2715,Z2715⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4088,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1107,(R (R Z5219 u91 91) u124 124),Z1107,Z1107⟩,⟨(R (R Z2029 u101 101) u111 111),Z6310,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u57 Z2929 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4435 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1271 121),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6682,Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z670,(R Z4768 u78 78),Z670,Z670⟩,⟨(R Z1495 u125 125),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩,⟨⟨Z905,(R Z4955 u91 91),Z905,Z905⟩,⟨Z1802,(R Z5804 u124 124),Z1802,Z1802⟩,⟨(R u117 Z2742 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5010,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R (R Z7292 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4261 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,(R Z5265 u124 124),Z1135,Z1135⟩,⟨(R u57 Z2093 57),Z6418,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2955 57),Z7713,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z518,Z4531,Z518,Z518⟩,⟨Z1334,(R (R Z5491 u91 91) u124 124),Z1334,Z1334⟩,⟨Z2360,Z6781,Z2360,Z2360⟩,Z3359⟩,⟨⟨Z736,(R Z4819 u78 78),Z736,Z736⟩,⟨(R Z1551 u78 78),(R (R Z5637 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2623,(R (R Z7036 u64 64) u128 128),Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5055 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1966 102),Z6102,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2844 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z333,(R (R Z4330 u91 91) u106 106),Z333,Z333⟩,⟨Z1173,(R (R Z5345 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2157,Z6502,Z2157,Z2157⟩,⟨(R u57 Z3015 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4611 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z5519 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2420,(R (R Z6868 u64 64) u128 128),Z2420,Z2420⟩,Z3422⟩,⟨⟨(R Z783 u32 32),(R (R Z4864 u78 78) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1599,(R Z5708 u106 106),Z1599,Z1599⟩,⟨Z2672,Z7119,Z2672,Z2672⟩,Z3661⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3990 u78 78) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6190,Z1995,Z1995⟩,⟨(R Z2907 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4388,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),Z5413,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,Z6606,Z2223,Z2223⟩,⟨(R Z3181 u64 64),(R Z7824 u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4726 u124 124),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5581 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2478 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3491⟩,⟨⟨(R u65 Z854 65),(R (R Z4898 u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),(R Z5770 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2721 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4120,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨(R Z2052 u38 38),Z6326,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4444 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1299,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨Z2254,(R Z6702 u111 111),Z2254,Z2254⟩,⟨Z3255,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z705,(R Z4778 u78 78),Z705,Z705⟩,⟨Z1507,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6983,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨Z914,(R (R Z4966 u32 32) u96 96),Z914,Z914⟩,⟨Z1813,Z5838,Z1813,Z1813⟩,⟨Z2753,Z7241,Z2753,Z2753⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5025,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5986,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z7434,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z301,(R Z4275 u106 106),Z301,Z301⟩,⟨Z1155,(R Z5282 u124 124),Z1155,Z1155⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2981 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4566 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1338,(R (R Z5500 u91 91) u124 124),Z1338,Z1338⟩,⟨(R u109 (R u102 Z2376 102) 109),(R Z6790 u111 111),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3378⟩,⟨⟨(R u77 Z743 77),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1565,(R (R Z5641 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2645,(R (R Z7052 u64 64) u128 128),Z2645,Z2645⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z5067,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6125,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u117 Z2848 117),(R Z7480 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4350 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1179,Z1179⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7768 u64 64) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4663 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,Z5536,Z1403,Z1403⟩,⟨Z2455,(R (R Z6880 u64 64) u128 128),Z2455,Z2455⟩,Z3428⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4872 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),Z5723,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,(R Z7134 u111 111),Z2680,Z2680⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4056,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5175 u124 124),Z1088,Z1088⟩,⟨Z2009,Z6214,Z2009,Z2009⟩,⟨(R Z2911 u128 128),Z7580,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4410 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),(R Z5422 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,(R Z6642 u111 111),Z2235,Z2235⟩,⟨Z3204,(R (R Z7832 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4740 u78 78),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1471 u13 13),(R (R Z5599 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2495,Z6937,Z2495,Z2495⟩,Z3503⟩,⟨⟨Z885,(R Z4903 u78 78),Z885,Z885⟩,⟨(R Z1762 u106 106),(R Z5774 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2726 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4194 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,(R (R Z5236 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u102 Z2059 102),(R (R Z6345 u64 64) u128 128),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2942 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R (R Z4456 u32 32) u96 96),Z462,Z462⟩,⟨Z1310,(R Z5458 u91 91),Z1310,Z1310⟩,⟨Z2266,Z6713,Z2266,Z2266⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z713,(R Z4793 u78 78),Z713,Z713⟩,⟨Z1517,(R (R Z5618 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2581,(R Z6998 u111 111),Z2581,Z2581⟩,Z3577⟩,⟨⟨Z935,(R (R Z4982 u32 32) u96 96),Z935,Z935⟩,⟨Z1817,(R Z5847 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2760 53),(R Z7254 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26258 ok26258)
