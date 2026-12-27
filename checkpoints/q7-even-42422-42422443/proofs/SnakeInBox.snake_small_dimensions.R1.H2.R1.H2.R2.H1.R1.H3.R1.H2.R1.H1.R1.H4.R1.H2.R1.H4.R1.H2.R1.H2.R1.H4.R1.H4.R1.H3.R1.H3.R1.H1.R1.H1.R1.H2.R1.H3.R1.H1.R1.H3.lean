import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s15727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265069182209072152622) (lf 155653) (lf 155653)) (node (lf 34637904994347) (lf 140753058463764) (lf 34637904994347) (lf 34637904994347)) (lf 17114554583) (lf 3457387)) (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 972862188082102298) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1941675) (lf 1080958477495304236)) (node (node (lf 2214797333) (lf 7674584201973245181964) (lf 2214797333) (lf 2214797333)) (node (lf 7047028805) (lf 1153022671488221232) (lf 7047028805) (lf 7047028805)) (lf 8121147479) (lf 15436128358)) (node (node (lf 2886000675) (lf 1153024868229808142) (lf 2886000675) (lf 2886000675)) (lf 44535523155985) (lf 3309861) (lf 9060712548))) (node (node (node (lf 1335435) (lf 983092) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 720658409925640214) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15101272273) (lf 3219847)) (node (node (lf 81605370723245044590043142) (lf 1008919574550937678) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 68723570810925) (lf 7969822190140798730272) (lf 68723570810925) (lf 68723570810925)) (lf 16175177901) (lf 95666438078510)) (node (node (lf 50031738740763) (lf 140746884349964) (lf 50031738740763) (lf 50031738740763)) (node (lf 6107553867) (lf 1153040263674527792) (lf 6107553867) (lf 6107553867)) (lf 1007675) (lf 981896878013235276)) (node (node (lf 8486285992611741450374) (lf 720658405899026452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8855446076609906933904) (lf 3391803) (lf 1008901980485435422))) (node (node (node (lf 581639) (lf 12483264570) (lf 581639) (lf 581639)) (node (lf 1080961228892078224) (lf 891795195766030358) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 108203214782563847118798886) (lf 119855693643783)) (node (node (lf 9731956877) (lf 720652908340871180) (lf 9731956877) (lf 9731956877)) (node (lf 69823216607263) (lf 972865486616985632) (lf 69823216607263) (lf 69823216607263)) (lf 16175194287) (lf 8926494772)) (node (node (lf 2214764557) (lf 675618015605342222) (lf 2214764557) (lf 2214764557)) (node (lf 100344827939107644646129676) (lf 1153029269363392572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140754603065534) (lf 113258624155726)) (node (node (lf 15637749927) (lf 792721498568917012) (lf 15637749927) (lf 15637749927)) (lf 66526963769431) (lf 3260753) (lf 112158508154910))) (node (node (node (lf 1384593) (lf 123159932829786) (lf 1384593) (lf 1384593)) (node (lf 34638307581975) (lf 1153011674895384602) (lf 34638307581975) (lf 34638307581975)) (lf 1080992019110232232) (lf 9060679710)) (node (node (lf 3556974613) (lf 6789095450437302304780) (lf 3556974613) (lf 3556974613)) (node (lf 98531217785703672605851654) (lf 140748494962724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303419314353) (lf 8926494774)) (node (node (lf 17044242358287) (lf 720654011879129102) (lf 17044242358287) (lf 17044242358287)) (node (lf 12322920481182758551566) (lf 1044949469739319376) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3326217) (lf 119855828107354)) (node (node (lf 97318390292621) (lf 101161244229652) (lf 97318390292621) (lf 97318390292621)) (lf 68725987057755) (lf 3539291) (lf 11677368366)))) (node (node (node (node (lf 548875) (lf 8855446057362144362542) (lf 548875) (lf 548875)) (node (lf 34637904994319) (lf 7010456384819777716246) (lf 34637904994319) (lf 34637904994319)) (lf 139653010899158) (lf 3457393)) (node (node (lf 5167751181) (lf 139654083887216) (lf 5167751181) (lf 5167751181)) (node (lf 105015911211163) (lf 738678305993293856) (lf 105015911211163) (lf 105015911211163)) (lf 130857723052202) (lf 11678031918)) (node (node (lf 5972959257) (lf 828739303424589836) (lf 5972959257) (lf 5972959257)) (node (lf 13490512069) (lf 7674692308155511570480) (lf 13490512069) (lf 13490512069)) (lf 8523800631) (lf 1089656)) (node (node (lf 55528894308389) (lf 1153029266276384782) (lf 55528894308389) (lf 55528894308389)) (lf 62128917192781) (lf 3326247) (lf 126452897874022))) (node (node (node (lf 7158066364012550996100) (lf 13690830902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 6789194535126662774806) (lf 62125695688745) (lf 62125695688745)) (lf 15101206689) (lf 3441021)) (node (node (lf 927837190414786694) (lf 1008926171620704346) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548474) (lf 7674692299359418548256) (lf 1548474) (lf 1548474)) (lf 8523751535) (lf 425989)) (node (node (lf 119859250946194) (lf 720654007852498958) (lf 119859250946194) (lf 119859250946194)) (node (lf 14698537163) (lf 1153024871048380472) (lf 14698537163) (lf 14698537163)) (lf 1711436586065559612) (lf 1080976069681348684)) (node (node (lf 2751782949) (lf 82469546278932) (lf 2751782949) (lf 2751782949)) (lf 1769668) (lf 3178821) (lf 13690830878))) (node (node (node (lf 1630343) (lf 123158993305676) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 1044917583902113814) (lf 3959873587) (lf 3959873587)) (lf 130857454854342) (lf 102263507337246)) (node (node (lf 10805715085) (lf 846753699786293260) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 1153049058693939232) (lf 1597507) (lf 1597507)) (lf 17114718415) (lf 112159112134710)) (node (node (lf 6241394701) (lf 6789095451536813932558) (lf 6241394701) (lf 6241394701)) (node (lf 130306155323533) (lf 1153035866433257532) (lf 130306155323533) (lf 130306155323533)) (lf 17249059040) (lf 117656670470230)) (node (node (lf 3154485291) (lf 891800691847462932) (lf 3154485291) (lf 3154485291)) (lf 15101272279) (lf 3473751) (lf 1080983764853276702))) (node (node (node (lf 1646761) (lf 14630748250) (lf 1646761) (lf 1646761)) (node (lf 93696104730988573316399126) (lf 1153018271965249562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 909421) (lf 94566925893676)) (node (node (lf 84022336846697872777953286) (lf 6493974566855176880140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7896134315035445444742) (lf 1153018272770555942) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8892402629997261095088) (lf 13691297868)) (node (node (lf 10551816850933027127318) (lf 7674593210272011567118) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 14027448519) (lf 140753058463836) (lf 14027448519) (lf 14027448519)) (lf 3260687) (lf 1035951068658057312)) (node (node (lf 97318390243469) (lf 1044938474622779412) (lf 97318390243469) (lf 97318390243469)) (lf 8389369947) (lf 3490145) (lf 112161863598126)))) (node (node (node (node (lf 1204357) (lf 13690830900) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 1153006177068728342) (lf 97318524510351) (lf 97318524510351)) (lf 1843297) (lf 3539315)) (node (node (lf 918813498284261508) (lf 8043708269816829296716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104466155389082) (lf 7674638256163890004000) (lf 104466155389082) (lf 104466155389082)) (lf 7584194637) (lf 981880385204600878)) (node (node (lf 14563877015) (lf 855760901188861964) (lf 14563877015) (lf 14563877015)) (node (lf 14027399365) (lf 1153024870511509552) (lf 14027399365) (lf 14027399365)) (lf 66527500640313) (lf 17046683653)) (node (node (lf 774711505958748292) (lf 936826793993306126) (lf 774711505958748292) (lf 774711505958748292)) (lf 101553901350691461164236816) (lf 3178801) (lf 131950456045680))) (node (node (node (lf 303109) (lf 15033172022) (lf 303109) (lf 303109)) (node (lf 132503030849709) (lf 6936804516513626652694) (lf 132503030849709) (lf 132503030849709)) (lf 843875) (lf 3359103)) (node (node (lf 2214731791) (lf 936839988602601510) (lf 2214731791) (lf 2214731791)) (node (lf 34638576148511) (lf 1153024869437767712) (lf 34638576148511) (lf 34638576148511)) (lf 7449927759) (lf 113258623778868)) (node (node (lf 4093911067) (lf 140747017977870) (lf 4093911067) (lf 4093911067)) (node (lf 1679437) (lf 936849883737489464) (lf 1679437) (lf 1679437)) (lf 1720444884832141422) (lf 112159112527948)) (node (node (lf 3288670245) (lf 828746997589819412) (lf 3288670245) (lf 3288670245)) (lf 12618104419557713788998) (lf 3211591) (lf 15033171998))) (node (node (node (lf 1253511) (lf 119860592590926) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 6789122479731647971354) (lf 31339638464533) (lf 31339638464533)) (lf 130857387475110) (lf 112159246352414)) (node (node (lf 14027071633) (lf 972854491231715340) (lf 14027071633) (lf 14027071633)) (node (lf 111063963566275) (lf 1153018272636338212) (lf 111063963566275) (lf 111063963566275)) (lf 62129454063665) (lf 117656670355510)) (node (node (lf 6241624085) (lf 693632414114856974) (lf 6241624085) (lf 6241624085)) (node (lf 8707800064226900869260) (lf 140750105575484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3416479) (lf 117656670634070)) (node (node (lf 11611234467) (lf 1044923081459761172) (lf 11611234467) (lf 11611234467)) (lf 1008925627905540248) (lf 3227993) (lf 1144037459110920222))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (node (lf 11511025036863824265240) (lf 846761398515499034) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 909387) (lf 11543830572)) (node (node (lf 963853893275631750) (lf 7305631306099873546252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486466157489704943750) (lf 1153024869840420902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974947) (lf 14362402902)) (node (node (lf 6509830175) (lf 7010555459613533536270) (lf 6509830175) (lf 6509830175)) (lf 13893197967) (lf 3326229) (lf 1144037459715145824)) (node (node (lf 130304812884109) (lf 936856480001851412) (lf 130304812884109) (lf 130304812884109)) (lf 8389369933) (lf 3424613) (lf 123156980039726)))) (node (node (node (node (lf 1204359) (lf 15033172020) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 7010483406417541988374) (lf 131403519221903) (lf 131403519221903)) (lf 53332287299617) (lf 3424633)) (node (node (lf 43433863667727) (lf 8265123242996786741326) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 6936804522011184791584) (lf 4094124077) (lf 4094124077)) (lf 8389501005) (lf 95666437914670)) (node (node (lf 1269787) (lf 1153035863212032012) (lf 1269787) (lf 1269787)) (node (lf 15638077641) (lf 7969930285327948841008) (lf 15638077641) (lf 15638077641)) (lf 13872496543862660726840) (lf 927853682350473292)) (node (node (lf 88858040197222780681601030) (lf 1044913185855602702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8855446076609906966728) (lf 3424567) (lf 139647037456504))) (node (node (node (lf 1613957) (lf 1015862) (lf 1613957) (lf 1613957)) (node (lf 132503030833297) (lf 1153024868766679062) (lf 132503030833297) (lf 132503030833297)) (lf 13134568224772871192612) (lf 3473791)) (node (node (lf 3288473613) (lf 7674485122781442850828) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705567) (lf 891800693324169248) (lf 69823216705567) (lf 69823216705567)) (lf 7449731119) (lf 6711312391)) (node (node (lf 6241345557) (lf 6789077437138304417806) (lf 6241345557) (lf 6241345557)) (node (lf 59929625468997) (lf 1044936275599786040) (lf 59929625468997) (lf 59929625468997)) (lf 14093884496544902529086) (lf 113258623959118)) (node (node (lf 7046897705) (lf 936833390257324052) (lf 7046897705) (lf 7046897705)) (lf 119311441649815) (lf 3408207) (lf 983070))) (node (node (node (lf 1253509) (lf 119861129461846) (lf 1253509) (lf 1253509)) (node (lf 34638441930791) (lf 7674566195271317061658) (lf 34638441930791) (lf 34638441930791)) (lf 66528037642343) (lf 123154362794014)) (node (node (lf 1812111379) (lf 5903633720499123699724) (lf 1812111379) (lf 1812111379)) (node (lf 918844288368394372) (lf 846766896073637924) (lf 918844288368394372) (lf 918844288368394372)) (lf 141303419363537) (lf 9060515894)) (node (node (lf 34636831121435) (lf 6936696425724523053070) (lf 34636831121435) (lf 34636831121435)) (node (lf 1695823) (lf 972886377337913414) (lf 1695823) (lf 1695823)) (lf 3211529) (lf 1035947770123173978)) (node (node (lf 12550758539) (lf 96763197653012) (lf 12550758539) (lf 12550758539)) (lf 12765696388745191309338) (lf 3391835) (lf 11543150636))) (node (node (node (lf 13624254603) (lf 15435874404) (lf 13624254603) (lf 13624254603)) (node (lf 12416516248) (lf 891797394789285914) (lf 12416516248) (lf 12416516248)) (lf 614443) (lf 963864887183458348)) (node (node (lf 1677910037) (lf 8560009903114404757516) (lf 1677910037) (lf 1677910037)) (node (lf 5973286983) (lf 972868785151868966) (lf 5973286983) (lf 5973286983)) (lf 679987) (lf 15033475168)) (node (node (lf 15033704592) (lf 7010591488410552565774) (lf 15033704592) (lf 15033704592)) (lf 8781587041621250719886) (lf 3293463) (lf 131950455947364)) (node (node (lf 8707709974640019669132) (lf 118753430536212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101255887) (lf 3457383) (lf 7600977388355065577518))))) (node (node (node (node (node (lf 548869) (lf 927837189072076846) (lf 548869) (lf 548869)) (node (lf 26941189349391) (lf 5903651740395191353366) (lf 26941189349391) (lf 26941189349391)) (lf 17114554575) (lf 3285391)) (node (node (lf 13624369291) (lf 15436021862) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 1153040262198132762) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1958091) (lf 94566926450732)) (node (node (lf 3825410069) (lf 6936768482219049484300) (lf 3825410069) (lf 3825410069)) (node (lf 5973352521) (lf 7010609521500759752752) (lf 5973352521) (lf 5973352521)) (lf 8121147447) (lf 15436144742)) (node (node (lf 11208532131) (lf 855762000700489742) (lf 11208532131) (lf 11208532131)) (lf 62128917192783) (lf 3227943) (lf 139647037456484))) (node (node (node (lf 1597579) (lf 1015860) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 1153009475603660822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 17248821465) (lf 3375485)) (node (node (lf 783705509597364358) (lf 1080977168588996686) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8389107765) (lf 828750298540867616) (lf 8389107765) (lf 8389107765)) (lf 15906480301) (lf 95666572296238)) (node (node (lf 120409073868947) (lf 1153049057351761932) (lf 120409073868947) (lf 120409073868947)) (node (lf 13893214411) (lf 140749300269104) (lf 13893214411) (lf 13893214411)) (lf 68726792364093) (lf 112159112331340)) (node (node (lf 1035920284480454790) (lf 828744798566531092) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8855446076609772716176) (lf 3522875) (lf 1080959575597105182))) (node (node (node (lf 1171591) (lf 139650460008506) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 936831192039817238) (lf 3691421747) (lf 3691421747)) (lf 108203214782563297027211302) (lf 95666571690014)) (node (node (lf 10805715087) (lf 738667307118788620) (lf 10805715087) (lf 10805715087)) (node (lf 140200551866543) (lf 1153040262600785952) (lf 140200551866543) (lf 140200551866543)) (lf 17114718439) (lf 102263507337270)) (node (node (lf 4093911061) (lf 1153003977508569102) (lf 4093911061) (lf 4093911061)) (node (lf 114912724082829) (lf 1153030368875036732) (lf 114912724082829) (lf 114912724082829)) (lf 141304358904033) (lf 113258758373454)) (node (node (lf 12416524453) (lf 828750296124751892) (lf 12416524453) (lf 12416524453)) (lf 12691792317210438467608) (lf 3342673) (lf 1080977167783411742))) (node (node (node (lf 1646737) (lf 14630551642) (lf 1646737) (lf 1646737)) (node (lf 93696104730989123407855654) (lf 1153012774407028762) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 128108541313192) (lf 9060712478)) (node (node (lf 10182836929063844724740) (lf 6936669403027247153164) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 1153049058962374692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419117745) (lf 139647037456438)) (node (node (lf 34636696870935) (lf 1153009475066789902) (lf 34636696870935) (lf 34636696870935)) (node (lf 12322920480632667160590) (lf 140751447752784) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3195149) (lf 123154228609120)) (node (node (lf 95119232770189) (lf 140749836845076) (lf 95119232770189) (lf 95119232770189)) (lf 6510321755) (lf 3318163) (lf 11677384750)))) (node (node (node (node (lf 286739) (lf 1080959576402952238) (lf 286739) (lf 286739)) (node (lf 34637770711055) (lf 7305604289999667413014) (lf 34637770711055) (lf 34637770711055)) (lf 139653010899150) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 1015928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466222637226) (lf 747685505248051232) (lf 104466222637226) (lf 104466222637226)) (lf 1941613) (lf 11678048302)) (node (node (lf 5973155865) (lf 1153022669072302092) (lf 5973155865) (lf 5973155865)) (node (lf 14027399367) (lf 7969840213335401267248) (lf 14027399367) (lf 14027399367)) (lf 7986798679) (lf 1106040)) (node (node (lf 55528894341157) (lf 7674737325460087685134) (lf 55528894341157) (lf 55528894341157)) (lf 53331750395921) (lf 3457325) (lf 126452763689062))) (node (node (node (lf 1089541) (lf 13825065014) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 6936768487716607623190) (lf 62125695688721) (lf 62125695688721)) (lf 17248821409) (lf 3473789)) (node (node (lf 927837190347636870) (lf 8855473103149164445786) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1548460) (lf 7969840204539308245024) (lf 1548460) (lf 1548460)) (lf 7584211023) (lf 1089588)) (node (node (lf 119859250946186) (lf 828740400520003598) (lf 119859250946186) (lf 119859250946186)) (node (lf 14698504387) (lf 855785090444673080) (lf 14698504387) (lf 14698504387)) (lf 14020088513050138345532) (lf 1080976069815566412)) (node (node (lf 3288670247) (lf 140747554865172) (lf 3288670247) (lf 3288670247)) (lf 1761367) (lf 3195205) (lf 13825064990))) (node (node (node (lf 598041) (lf 13691191372) (lf 598041) (lf 598041)) (node (lf 31339638579237) (lf 140747555438614) (lf 31339638579237) (lf 31339638579237)) (lf 130857454854310) (lf 102263641554974)) (node (node (lf 11879456909) (lf 855760899175251980) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 6789149506826970382372) (lf 4765294659) (lf 4765294659)) (lf 17114718383) (lf 112159246352438)) (node (node (lf 6241624097) (lf 7010456380421731205134) (lf 6241624097) (lf 6241624097)) (node (lf 130305886822541) (lf 972880879779774524) (lf 130305886822541) (lf 130305886822541)) (lf 141304291786976) (lf 1035945571099918422)) (node (node (lf 3959791659) (lf 936836688792256532) (lf 3959791659) (lf 3959791659)) (lf 14564384969) (lf 3490135) (lf 119855089664030))) (node (node (node (lf 7379454317793767374980) (lf 139652607492186) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772813353) (lf 7010591495007622332442) (lf 31339772813353) (lf 31339772813353)) (lf 893003) (lf 94566925910060)) (node (node (lf 84023517438318590189256710) (lf 6789122472035066576908) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8486430125394151096454) (lf 7231952430489609371686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9445818464107209818288) (lf 13825515598)) (node (node (lf 1318945) (lf 747675609643401230) (lf 1318945) (lf 1318945)) (lf 16040730831) (lf 3178773) (lf 1080987064797626464)) (node (node (lf 103915728511117) (lf 140750105313300) (lf 103915728511117) (lf 103915728511117)) (lf 68725987057741) (lf 3514795) (lf 113261375242286)))) (node (node (node (node (lf 1335429) (lf 13825065012) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 6493974572352735019030) (lf 105015240155303) (lf 105015240155303)) (lf 53332555800657) (lf 3252619)) (node (node (lf 918828891648401540) (lf 927853681746493516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548349) (lf 7969786161343779700768) (lf 1548349) (lf 1548349)) (lf 8389501029) (lf 981880385338818606)) (node (node (lf 12416458905) (lf 1153025967607234572) (lf 12416458905) (lf 12416458905)) (node (lf 14564270277) (lf 855780692398161968) (lf 14564270277) (lf 14564270277)) (lf 1693419988264484952) (lf 17046741118)) (node (node (lf 92370051022980) (lf 1153035863346249742) (lf 92370051022980) (lf 92370051022980)) (lf 123709085573325) (lf 3211569) (lf 1144046255808168048))) (node (node (node (lf 565253) (lf 819254) (lf 565253) (lf 565253)) (node (lf 132503030849705) (lf 7010591492808599076886) (lf 132503030849705) (lf 132503030849705)) (lf 57731139018789) (lf 3383707)) (node (node (lf 3288473615) (lf 101161714286648) (lf 3288473615) (lf 3288473615)) (node (lf 69823216705591) (lf 855771896305139744) (lf 69823216705591) (lf 69823216705591)) (lf 7449927727) (lf 119855693643828)) (node (node (lf 6241394715) (lf 5682272792713718054926) (lf 6241394715) (lf 6241394715)) (node (lf 44535388921925) (lf 1153035866164822072) (lf 44535388921925) (lf 44535388921925)) (lf 14093884496544902529086) (lf 112159246745676)) (node (node (lf 3825541157) (lf 846761396367736852) (lf 3825541157) (lf 3825541157)) (lf 12618104419557713788950) (lf 3260743) (lf 819230))) (node (node (node (lf 1384583) (lf 13825409102) (lf 1384583) (lf 1384583)) (node (lf 33538661720085) (lf 6936696432321592819738) (lf 33538661720085) (lf 33538661720085)) (lf 1908841) (lf 113258757996574)) (node (node (lf 14027202705) (lf 76971988123660) (lf 14027202705) (lf 14027202705)) (node (lf 1613893) (lf 7674674287159932289060) (lf 1613893) (lf 1613893)) (lf 13577312605488510992464) (lf 119855693643830)) (node (node (lf 6241624077) (lf 1153006176531857422) (lf 6241624077) (lf 6241624077)) (node (lf 1062963875027697804) (lf 1153049060572987452) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3514795) (lf 119855693725786)) (node (node (lf 12550774955) (lf 140748226035732) (lf 12550774955) (lf 12550774955)) (lf 1794139) (lf 3277145) (lf 1080990361923141662))) (node (node (node (lf 9597722763) (lf 15033368672) (lf 9597722763) (lf 9597722763)) (node (lf 1515688) (lf 1153024869035114522) (lf 1515688) (lf 1515688)) (lf 909355) (lf 918828890909671468)) (node (node (lf 117657945956486) (lf 7674566187574735667212) (lf 117657945956486) (lf 117657945956486)) (node (lf 1646665) (lf 855775194840023078) (lf 1646665) (lf 1646665)) (lf 974931) (lf 14630821978)) (node (node (lf 10805772432) (lf 792711605917188110) (lf 10805772432) (lf 10805772432)) (lf 16040714439) (lf 3162391) (lf 126452763508836)) (node (node (lf 6936768500368374268044) (lf 108857825738772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101288663) (lf 3457381) (lf 11677925422)))) (node (node (node (node (lf 1335431) (lf 819252) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 7305631311597431685142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 81604190059559036492267526) (lf 8855419053356566134862) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 68723570860077) (lf 7010591498306157215776) (lf 68723570860077) (lf 68723570860077)) (lf 8389500973) (lf 95666572132398)) (node (node (lf 3959676955) (lf 972854491500707852) (lf 3959676955) (lf 3959676955)) (node (lf 15638143177) (lf 936845485690978352) (lf 15638143177) (lf 15638143177)) (lf 1024123) (lf 927853682484691020)) (node (node (lf 88859811084653856798556166) (lf 140747018567694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8265082710607389065360) (lf 3473719) (lf 139647037456508))) (node (node (node (lf 122887) (lf 17046683702) (lf 122887) (lf 122887)) (node (lf 797232803100295312) (lf 855766398747000854) (lf 797232803100295312) (lf 797232803100295312)) (lf 1892455) (lf 3506559)) (node (node (lf 5435957261) (lf 639588119074684940) (lf 5435957261) (lf 5435957261)) (node (lf 34638307647519) (lf 1153030366995988512) (lf 34638307647519) (lf 34638307647519)) (lf 16175194343) (lf 131950321729588)) (node (node (lf 4093861901) (lf 7010438366023221690382) (lf 4093861901) (lf 4093861901)) (node (lf 51132458639373) (lf 140749837140024) (lf 51132458639373) (lf 51132458639373)) (lf 17249067247) (lf 113258758176846)) (node (node (lf 11342766245) (lf 972862187813158932) (lf 11342766245) (lf 11342766245)) (lf 14430036119) (lf 3457359) (lf 1015838))) (node (node (node (lf 1384581) (lf 131955757547606) (lf 1384581) (lf 1384581)) (node (lf 34638441930775) (lf 7969714100451206758426) (lf 34638441930775) (lf 34638441930775)) (lf 66528037642341) (lf 9060515870)) (node (node (lf 10403111059) (lf 7674521151578461880332) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 1153024869706203172) (lf 1630279) (lf 1630279)) (lf 132507191877809) (lf 131950321729590)) (node (node (lf 18144022421519) (lf 7010483402019495477262) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535523106831) (lf 1044943972181180486) (lf 44535523106831) (lf 44535523106831)) (lf 3227913) (lf 1080983766262743130)) (node (node (lf 1417261) (lf 140749299908628) (lf 1417261) (lf 1417261)) (lf 12765696388194831515674) (lf 3440987) (lf 102266124582956))) (node (node (node (lf 10403045515) (lf 16107044964) (lf 10403045515) (lf 10403045515)) (node (lf 12416516248) (lf 1153030366593335322) (lf 12416516248) (lf 12416516248)) (lf 109412288176133264657432618) (lf 981879285692973100)) (node (node (lf 2214797335) (lf 1153009474932572172) (lf 2214797335) (lf 2214797335)) (node (lf 7047028807) (lf 1044926379995136038) (lf 7047028807) (lf 7047028807)) (lf 13651140118577370775602) (lf 15033491552)) (node (node (lf 123156108083344) (lf 828740402936217614) (lf 123156108083344) (lf 123156108083344)) (lf 44535523156041) (lf 3490079) (lf 8926462052)) (node (node (lf 8707709976289488437388) (lf 140751984590868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17114603735) (lf 3506535) (lf 8265060175009817395246))))) (node (node (node (node (node (lf 155659) (lf 9371873826633658515502) (lf 155659) (lf 155659)) (node (lf 34637904994343) (lf 6493947550754970746902) (lf 34637904994343) (lf 34637904994343)) (lf 17114521807) (lf 3375473)) (node (node (lf 1155085) (lf 16107110512) (lf 1155085) (lf 1155085)) (node (lf 105016045559963) (lf 140747823874074) (lf 105016045559963) (lf 105016045559963)) (lf 1958059) (lf 94566926483500)) (node (node (lf 5972893717) (lf 792710506405560332) (lf 5972893717) (lf 5972893717)) (node (lf 7047094345) (lf 7231970450385677025328) (lf 7047094345) (lf 7047094345)) (lf 8523800679) (lf 16107217008)) (node (node (lf 11476983971) (lf 1153025967741452302) (lf 11476983971) (lf 11476983971)) (lf 53331750412305) (lf 3260711) (lf 1080990363332509798))) (node (node (node (lf 1335443) (lf 17046683700) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 747680007689912342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101272225) (lf 3391869)) (node (node (lf 927820697673220230) (lf 8855419057754612645974) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8389107757) (lf 1153022670414479392) (lf 8389107757) (lf 8389107757)) (lf 1957999) (lf 95666572329006)) (node (node (lf 102264984453258) (lf 675618010907705358) (lf 102264984453258) (lf 102264984453258)) (node (lf 14698520779) (lf 1153049059767681072) (lf 14698520779) (lf 14698520779)) (lf 1711436586065690716) (lf 112159246549068)) (node (node (lf 1035923583015338118) (lf 855766396733407252) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107619411) (lf 3350935) (lf 426014))) (node (node (node (lf 1237127) (lf 117661435084876) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 1153035863883120662) (lf 3959857203) (lf 3959857203)) (lf 128108608413863) (lf 8925921310)) (node (node (lf 11879456911) (lf 792710503452540940) (lf 11879456911) (lf 11879456911)) (node (lf 17047216314) (lf 1044923081460252704) (lf 17047216314) (lf 17047216314)) (lf 16040911055) (lf 1089590)) (node (node (lf 6241394709) (lf 5903651735997144842254) (lf 6241394709) (lf 6241394709)) (node (lf 112713566560397) (lf 7969930291925018607676) (lf 112713566560397) (lf 112713566560397)) (lf 141304291786976) (lf 1144027564110495822)) (node (node (lf 15637749925) (lf 846764694902669332) (lf 15637749925) (lf 15637749925)) (lf 12691900403601495359512) (lf 3359063) (lf 1080981565829988382))) (node (node (node (lf 1384601) (lf 131956025983066) (lf 1384601) (lf 1384601)) (node (lf 93696104730989123407855638) (lf 6936768489915630878746) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080992019110232232) (lf 139647037456414)) (node (node (lf 1237015) (lf 693631314603229196) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848774) (lf 6936768496512700645414) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9445818464107210014928) (lf 12483338298)) (node (node (lf 34636696870927) (lf 1153011674090078222) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027448523) (lf 1153049061915164752) (lf 14027448523) (lf 14027448523)) (lf 3162383) (lf 123154362826848)) (node (node (lf 103915460059277) (lf 855787287454646292) (lf 103915460059277) (lf 103915460059277)) (lf 68725718605901) (lf 3375457) (lf 981880382318624814)))) (node (node (node (node (lf 548883) (lf 442420) (lf 548883) (lf 548883)) (node (lf 91277957943849737030778894) (lf 7674539171474529533974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 139653010866382) (lf 3359091)) (node (node (lf 112711552868493) (lf 17046683768) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 6936768493214165762080) (lf 104466222637210) (lf 104466222637210)) (lf 7584194661) (lf 918829990421299246)) (node (node (lf 10805780631) (lf 846753701934104588) (lf 10805780631) (lf 10805780631)) (node (lf 14564270279) (lf 846773493143404592) (lf 14564270279) (lf 14564270279)) (lf 7986798647) (lf 1089660)) (node (node (lf 88253503491431971867082756) (lf 891790797719519246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 62128917192721) (lf 3522861) (lf 126452897906790))) (node (node (node (lf 106501) (lf 14362001462) (lf 106501) (lf 106501)) (node (lf 11215841098488869093392) (lf 7010555464011580047382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1153045214162190496) (lf 3506557)) (node (node (lf 1187857) (lf 1080990362728530022) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 846764697050382368) (lf 1564735) (lf 1564735)) (lf 7584210991) (lf 425991)) (node (node (lf 2214813717) (lf 855761998686879758) (lf 2214813717) (lf 2214813717)) (node (lf 14698504331) (lf 1153025970560024632) (lf 14698504331) (lf 14698504331)) (lf 14020088513050138345532) (lf 112159112495180)) (node (node (lf 3825541159) (lf 720660604922314772) (lf 3825541159) (lf 3825541159)) (lf 48934106587159) (lf 3342661) (lf 14362001438))) (node (node (node (lf 79791760605869320014184452) (lf 13691224140) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538930286629) (lf 6051252716781923729434) (lf 33538930286629) (lf 33538930286629)) (lf 1071984270166769830) (lf 1089566)) (node (node (lf 14026940557) (lf 891789696731086860) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 6936768495413189017636) (lf 13356277955) (lf 13356277955)) (lf 16040714415) (lf 113258623778870)) (node (node (lf 4093812749) (lf 7305604285601620901902) (lf 4093812749) (lf 4093812749)) (node (lf 1062963875027697860) (lf 1153040264479834172) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141304291786976) (lf 1080981567239487574)) (node (node (lf 3959808043) (lf 972865486348091412) (lf 3959808043) (lf 3959808043)) (lf 15101272265) (lf 3178841) (lf 1080987063388209182))) (node (node (node (lf 1138699) (lf 15033204832) (lf 1138699) (lf 1138699)) (node (lf 66524279136309) (lf 828747000005984282) (lf 66524279136309) (lf 66524279136309)) (lf 892971) (lf 837764097616855084)) (node (node (lf 84023517546404981246148614) (lf 6936696424625011425292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8486466154191170060422) (lf 8560118003799113007142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9445818464106941382832) (lf 13825531982)) (node (node (lf 2214846489) (lf 1153012773601722382) (lf 2214846489) (lf 2214846489)) (lf 14027448463) (lf 3195157) (lf 1080987064931844192)) (node (node (lf 130304007577741) (lf 104459779162132) (lf 130304007577741) (lf 130304007577741)) (lf 6510321741) (lf 3375461) (lf 117659421818926)))) (node (node (node (node (lf 1597573) (lf 14362001460) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 6789122477532624715798) (lf 105015240155279) (lf 105015240155279)) (lf 53332555800609) (lf 3375481)) (node (node (lf 1171471) (lf 981896877275037772) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 792721501521838112) (lf 4094124085) (lf 4094124085)) (lf 7315693645) (lf 1008901982968873006)) (node (node (lf 14563942553) (lf 891789698207891468) (lf 14563942553) (lf 14563942553)) (node (lf 15638012101) (lf 1153025970023153712) (lf 15638012101) (lf 15638012101)) (lf 1693419988264484920) (lf 17046683655)) (node (node (lf 56628003282983) (lf 972855591012335630) (lf 56628003282983) (lf 56628003282983)) (lf 132505178595533) (lf 3309873) (lf 8926494840))) (node (node (node (lf 1155205) (lf 16107044918) (lf 1155205) (lf 1155205)) (node (lf 132503030849681) (lf 1153022669743390742) (lf 132503030849681) (lf 132503030849681)) (lf 13134568226422340206660) (lf 3408255)) (node (node (lf 5435957263) (lf 639588114242846732) (lf 5435957263) (lf 5435957263)) (node (lf 34638576082975) (lf 1153025968949411872) (lf 34638576082975) (lf 34638576082975)) (lf 8523735119) (lf 123154228576308)) (node (node (lf 1812111373) (lf 5903633721598635327502) (lf 1812111373) (lf 1812111373)) (node (lf 44535388872717) (lf 972878680756518968) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884832141374) (lf 981897977390645326)) (node (node (lf 7046766629) (lf 855768595756695572) (lf 7046766629) (lf 7046766629)) (lf 12618104419007622332438) (lf 3342663) (lf 15435874334))) (node (node (node (lf 1646727) (lf 13825441870) (lf 1646727) (lf 1646727)) (node (lf 11363464596172608782372) (lf 7010483408616565243930) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62129454243941) (lf 117656804573214)) (node (node (lf 1204243) (lf 1044912086343385100) (lf 1204243) (lf 1204243)) (node (lf 11953832472922519257092) (lf 828752497564123172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13577312605488510992432) (lf 123154362794038)) (node (node (lf 18144022454295) (lf 6493974567954688507918) (lf 18144022454295) (lf 18144022454295)) (node (lf 1062962225558880396) (lf 140750239793214) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3383707) (lf 119855827943514)) (node (node (lf 12550791339) (lf 140748494503956) (lf 12550791339) (lf 12550791339)) (lf 12765696388745191374922) (lf 3342681) (lf 131949717749790))) (node (node (node (lf 10403029131) (lf 15033401440) (lf 10403029131) (lf 10403029131)) (node (lf 1515672) (lf 855768597770256410) (lf 1515672) (lf 1515672)) (lf 811083) (lf 918828891043889196)) (node (node (lf 117657878806662) (lf 7969714092754625363980) (lf 117657878806662) (lf 117657878806662)) (node (lf 4899528773) (lf 1153025969352065062) (lf 4899528773) (lf 4899528773)) (lf 974899) (lf 14630838362)) (node (node (lf 123156108083344) (lf 1153018271159943182) (lf 123156108083344) (lf 123156108083344)) (lf 13893165199) (lf 3227927) (lf 126452897726564)) (node (node (lf 8707709976289488486564) (lf 114355383959572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101288655) (lf 3359079) (lf 11677958190)))) (node (node (node (node (lf 1597575) (lf 15435874356) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 7674566193072293806102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1585320401323032608) (lf 3473785)) (node (node (lf 81605370651179753903570950) (lf 981897976786665550) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107771) (lf 7305739403486046912544) (lf 8389107771) (lf 8389107771)) (lf 7315497005) (lf 1080959577006932014)) (node (node (lf 6107160603) (lf 1153040261258608652) (lf 6107160603) (lf 6107160603)) (node (lf 5302231115) (lf 1153035865627951152) (lf 5302231115) (lf 5302231115)) (lf 1040507) (lf 963882479369502796)) (node (node (lf 88859811120685952352403462) (lf 1153049057485979662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8855378520966094717072) (lf 3309881) (lf 11543085086))) (node (node (node (lf 188423) (lf 1144034160575987766) (lf 188423) (lf 188423)) (node (lf 8855234388183685070992) (lf 1153025968278323222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57731273252903) (lf 3539327)) (node (node (lf 5436088337) (lf 1152999579327774732) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 936836689597956128) (lf 69823216672815) (lf 69823216672815)) (lf 17114734831) (lf 8926462004)) (node (node (lf 6241345549) (lf 7305586271203111387150) (lf 6241345549) (lf 6241345549)) (node (lf 100344827939109294114947140) (lf 1153049060304551992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17249067199) (lf 1080977169192976462)) (node (node (lf 11879653543) (lf 84668569567252) (lf 11879653543) (lf 11879653543)) (lf 118761685827734) (lf 3490127) (lf 17046683678))) (node (node (node (lf 1646725) (lf 14362280022) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 720660608948895770) (lf 31339772698647) (lf 31339772698647)) (lf 131957033582792) (lf 126452897726494)) (node (node (lf 10335994003) (lf 675616916093714444) (lf 10335994003) (lf 10335994003)) (node (lf 56630687948871) (lf 7674728330355460833316) (lf 56630687948871) (lf 56630687948871)) (lf 141303419347177) (lf 131950455947318)) (node (node (lf 34636831121431) (lf 7305631307199385174030) (lf 34636831121431) (lf 34636831121431)) (node (lf 12322920481182758551622) (lf 1153049061244076102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3260681) (lf 1080983766396960858)) (node (node (lf 90673421238059478307651620) (lf 846777889042399252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14698504347) (lf 3473755) (lf 11543740460))) (node (node (node (lf 11476787339) (lf 983140) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 936833391063072794) (lf 1531963) (lf 1531963)) (lf 1958125) (lf 1008900883457245228)) (node (node (lf 3825410071) (lf 6789140486433576091660) (lf 3825410071) (lf 3825410071)) (node (lf 5436416069) (lf 6936804530807277813808) (lf 5436416069) (lf 5436416069)) (lf 8523817079) (lf 1089636)) (node (node (lf 123156108083344) (lf 1153022669206519822) (lf 123156108083344) (lf 123156108083344)) (lf 53331750412365) (lf 3522847) (lf 9060679780)) (node (node (lf 1433647) (lf 127550328897556) (lf 1433647) (lf 1433647)) (lf 17114603727) (lf 3359083) (lf 7896134300734210031662))))) (node (node (node (node (node (lf 286731) (lf 8855419035764380090414) (lf 286731) (lf 286731)) (node (lf 26941189316623) (lf 6789095455934860443670) (lf 26941189316623) (lf 26941189316623)) (lf 123159933796558) (lf 3408241)) (node (node (lf 5167521805) (lf 16107143280) (lf 5167521805) (lf 5167521805)) (node (lf 103916399583387) (lf 1153049058291286042) (lf 103916399583387) (lf 103916399583387)) (lf 1663147) (lf 95666437521454)) (node (node (lf 3825475609) (lf 1153018271025725452) (lf 3825475609) (lf 3825475609)) (node (lf 7047159881) (lf 7305757426680649449520) (lf 7047159881) (lf 7047159881)) (lf 8523800663) (lf 16107233392)) (node (node (lf 1351717) (lf 7674728318260832927758) (lf 1351717) (lf 1351717)) (lf 62127843418185) (lf 3309863) (lf 126452763656294))) (node (node (node (lf 1597587) (lf 981897974504865844) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 1153012774138593302) (lf 62125695688749) (lf 62125695688749)) (lf 17248821457) (lf 3416479)) (node (node (lf 7600842263877932630150) (lf 1080981566635507798) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685099180) (lf 7010609512704666730528) (lf 12685099180) (lf 12685099180)) (lf 7584211047) (lf 8925921332)) (node (node (lf 119857170497674) (lf 693632409685622798) (lf 119857170497674) (lf 119857170497674)) (node (lf 13758980235) (lf 846777891189915704) (lf 13758980235) (lf 13758980235)) (lf 1711436586065690684) (lf 1035940073541779532)) (node (node (lf 1384489) (lf 972859988789870612) (lf 1384489) (lf 1384489)) (lf 1777861) (lf 3547567) (lf 442398))) (node (node (node (lf 1368199) (lf 119860458373196) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 972859989058846742) (lf 3557187603) (lf 3557187603)) (lf 131407143297191) (lf 9060139038)) (node (node (lf 14026940559) (lf 828739301008375820) (lf 14026940559) (lf 14026940559)) (node (lf 17047216302) (lf 140748226527264) (lf 17047216302) (lf 17047216302)) (lf 16040911023) (lf 1105974)) (node (node (lf 4093911053) (lf 6493947546356924235790) (lf 4093911053) (lf 4093911053)) (node (lf 114912724033677) (lf 936852082760745020) (lf 114912724033677) (lf 114912724033677)) (lf 17249059056) (lf 981902375437156438)) (node (node (lf 15637881001) (lf 855771894291628052) (lf 15637881001) (lf 15637881001)) (lf 12691900407449987383320) (lf 3424599) (lf 1008926169741606942))) (node (node (node (lf 1646745) (lf 14630715482) (lf 1646745) (lf 1646745)) (node (lf 93696104703966975552176150) (lf 792718202986954778) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 131957033337000) (lf 783720902088310828)) (node (node (lf 47832447049751) (lf 1153006176397639692) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023109831) (lf 792724800056721446) (lf 127008023109831) (lf 127008023109831)) (lf 9445818464107210014896) (lf 1080966174076698682)) (node (node (lf 34636696838159) (lf 6936723447322287325198) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912858300559) (lf 140751984623704) (lf 114912858300559) (lf 114912858300559)) (lf 3244303) (lf 1035951068523839584)) (node (node (lf 103915728511141) (lf 103360267517972) (lf 103915728511141) (lf 103915728511141)) (lf 6241869901) (lf 3408225) (lf 95665833558062)))) (node (node (node (node (lf 1138821) (lf 12482723892) (lf 1138821) (lf 1138821)) (node (lf 97318524510375) (lf 693636812161368086) (lf 97318524510375) (lf 97318524510375)) (lf 139652608213198) (lf 3424627)) (node (node (lf 774698310208405636) (lf 17046683772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103366643761306) (lf 7010555469509138186272) (lf 103366643761306) (lf 103366643761306)) (lf 8389533805) (lf 927837189676056622)) (node (node (lf 12416393367) (lf 1153024868095590412) (lf 12416393367) (lf 12416393367)) (node (lf 15638012103) (lf 8560136023695180660784) (lf 15638012103) (lf 15638012103)) (lf 7986667575) (lf 1106044)) (node (node (lf 88255274378863047984037892) (lf 1153030365788028942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 101553310987325458780586000) (lf 3457327) (lf 131950321827952))) (node (node (node (lf 172037) (lf 14630469686) (lf 172037) (lf 172037)) (node (lf 11216124826914660876304) (lf 1153018271696814102) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 827491) (lf 3539325)) (node (node (lf 1140973581) (lf 936826794463068174) (lf 1140973581) (lf 1140973581)) (node (lf 34638576148527) (lf 8560136014899087638560) (lf 34638576148527) (lf 34638576148527)) (lf 8523735143) (lf 112159112134708)) (node (node (lf 2214813709) (lf 78071499751438) (lf 2214813709) (lf 2214813709)) (node (lf 8043708269824413548682) (lf 1153030368606601272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2089087) (lf 112159246712908)) (node (node (lf 7046766631) (lf 792718200033984532) (lf 7046766631) (lf 7046766631)) (lf 48934106488855) (lf 3162439) (lf 14630469662))) (node (node (node (lf 1187975) (lf 139651667968076) (lf 1187975) (lf 1187975)) (node (lf 33538930286613) (lf 6493974574551758274586) (lf 33538930286613) (lf 33538930286613)) (lf 127558852591782) (lf 1105950)) (node (node (lf 11879587985) (lf 936825693675880460) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 792723700545093668) (lf 13624729795) (lf 13624729795)) (lf 1974385) (lf 113258757996598)) (node (node (lf 6241296397) (lf 7674539167076483022862) (lf 6241296397) (lf 6241296397)) (node (lf 936861435992506508) (lf 1044938474623041596) (lf 936861435992506508) (lf 936861435992506508)) (lf 17248944352) (lf 1080981567373705302)) (node (node (lf 11745468587) (lf 87967104499732) (lf 11745468587) (lf 11745468587)) (lf 15101272217) (lf 3211609) (lf 123153624596510))) (node (node (node (lf 1006739467) (lf 126458870415456) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136297) (lf 1153022670011826202) (lf 66524279136297) (lf 66524279136297)) (lf 909411) (lf 11543814188)) (node (node (lf 83573018345606) (lf 7010483400919983849484) (lf 83573018345606) (lf 83573018345606)) (node (lf 8486466157489772093574) (lf 1153022670817132582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9445818463007429755056) (lf 14362386518)) (node (node (lf 2214846481) (lf 6936768483318561112078) (lf 2214846481) (lf 2214846481)) (lf 13893198023) (lf 3277077) (lf 123154228805728)) (node (node (lf 103915460010125) (lf 140750239547412) (lf 103915460010125) (lf 103915460010125)) (lf 8389402717) (lf 3391845) (lf 119858445107246)))) (node (node (node (node (lf 1138823) (lf 14630469684) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 6936696430122569564182) (lf 131404458762415) (lf 131404458762415)) (lf 53332555735073) (lf 3408249)) (node (node (lf 43432789811215) (lf 1008918475039309900) (lf 43432789811215) (lf 43432789811215)) (node (lf 68723570860085) (lf 1153018272367902752) (lf 68723570860085) (lf 68723570860085)) (lf 7315693613) (lf 1008901983103090734)) (node (node (lf 14564139161) (lf 936825694481678348) (lf 14564139161) (lf 14564139161)) (node (lf 14564335817) (lf 1153030368069730352) (lf 14564335817) (lf 14564335817)) (lf 1693419988264353848) (lf 17046757502)) (node (node (lf 56628540203047) (lf 1153040261392826382) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353741) (lf 3424565) (lf 9060712568))) (node (node (node (lf 1351813) (lf 983094) (lf 1351813) (lf 1351813)) (node (lf 132503030833321) (lf 846759199492243478) (lf 132503030833321) (lf 132503030833321)) (lf 13134568226422340206628) (lf 3441023)) (node (node (lf 2214731789) (lf 5903597691702104670220) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 7674728328156437577760) (lf 69823216705583) (lf 69823216705583)) (lf 8523735087) (lf 8926298164)) (node (node (lf 4093861909) (lf 6493929531958414721038) (lf 4093861909) (lf 4093861909)) (node (lf 51132727140365) (lf 1153040264211398712) (lf 51132727140365) (lf 51132727140365)) (lf 1720444884832075838) (lf 1008919575154917454)) (node (node (lf 3825606697) (lf 891797393312530452) (lf 3825606697) (lf 3825606697)) (lf 14564384967) (lf 3457357) (lf 16107044894))) (node (node (node (lf 1187973) (lf 139651802185806) (lf 1187973) (lf 1187973)) (node (lf 11363464596172608782356) (lf 7305631313796454940698) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 66527500755045) (lf 119855827861534)) (node (node (lf 1543675923) (lf 140746883760140) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512800755716) (lf 1153022670682914852) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 13577312605488510795824) (lf 8926298166)) (node (node (lf 18144022454287) (lf 6789122473134578204686) (lf 18144022454287) (lf 18144022454287)) (node (lf 1062963875027648652) (lf 1153049061109858372) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3178761) (lf 1035947769988956250)) (node (node (lf 12550758563) (lf 846773490995822612) (lf 12550758563) (lf 12550758563)) (lf 12765696388745191374874) (lf 3359067) (lf 95669054717996))) (node (node (node (lf 11476770955) (lf 139653010145376) (lf 11476770955) (lf 11476770955)) (node (lf 12416516248) (lf 1153025968546758682) (lf 12416516248) (lf 12416516248)) (lf 811051) (lf 927836090164428844)) (node (node (lf 1253401) (lf 720652912367501324) (lf 1253401) (lf 1253401)) (node (lf 5436416071) (lf 936839988132839462) (lf 5436416071) (lf 5436416071)) (lf 811059) (lf 15033171973)) (node (node (lf 15033704600) (lf 6936804512115580141582) (lf 15033704600) (lf 15033704600)) (lf 16040714383) (lf 3277079) (lf 131950321729636)) (node (node (lf 8707655931444491223180) (lf 140751447654420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 17114603739) (lf 3408231) (lf 139649654702126)))) (node (node (node (node (lf 1204363) (lf 16107044916) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 7969714098252183502870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1585320401054597152) (lf 3187075)) (node (node (lf 81605370723237347941498886) (lf 9371927887421373104206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074925) (lf 7674674284960909033504) (lf 4094074925) (lf 4094074925)) (lf 16175177933) (lf 1080959577141149742)) (node (node (lf 6107389979) (lf 1044912086343974924) (lf 6107389979) (lf 6107389979)) (node (lf 6107537483) (lf 972874282710007856) (lf 6107537483) (lf 6107537483)) (lf 1007707) (lf 981896877879017548)) (node (node (lf 783718705347707014) (lf 693636807732150292) (lf 783718705347707014) (lf 783718705347707014)) (lf 8855446076609906966672) (lf 3359035) (lf 11677319198))) (node (node (node (lf 319495) (lf 139646433460278) (lf 319495) (lf 319495)) (node (lf 1080961229026295952) (lf 7674728322658879438870) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 108203214782563847118798918) (lf 9060139013)) (node (node (lf 5436219409) (lf 693631310173995020) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672799) (lf 1153035864554209312) (lf 69823216672799) (lf 69823216672799)) (lf 16175194319) (lf 8053489671)) (node (node (lf 6241624091) (lf 7674521152677973508110) (lf 6241624091) (lf 6241624091)) (node (lf 100344827939109294114947084) (lf 855787289467928636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718399) (lf 113258624122958)) (node (node (lf 12416524455) (lf 140747823333396) (lf 12416524455) (lf 12416524455)) (lf 1777753) (lf 3244369) (lf 981896874993221662))) (node (node (node (lf 1253521) (lf 139652339056726) (lf 1253521) (lf 1253521)) (node (lf 34638307680279) (lf 1153009475872096282) (lf 34638307680279) (lf 34638307680279)) (lf 131957033582760) (lf 131950455947294)) (node (node (lf 3556941843) (lf 5903651734897633214476) (lf 3556941843) (lf 3556941843)) (node (lf 98530627489893313900199942) (lf 1044925280483508260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419347121) (lf 8926462006)) (node (node (lf 34636831121423) (lf 7674566188674247294990) (lf 34636831121423) (lf 34636831121423)) (node (lf 100949364581849158054887438) (lf 1153040265822011472) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 3293449) (lf 119855693889626)) (node (node (lf 90673421238057828838834188) (lf 972878680487821332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14698496154) (lf 3490139) (lf 139649520484396))) (node (node (node (lf 13624270987) (lf 17046683748) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665770) (lf 1153035864151556122) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1941707) (lf 94566926286892)) (node (node (lf 5972893719) (lf 6936714439023520940044) (lf 5972893719) (lf 5972893719)) (node (lf 5973286981) (lf 828759094633889840) (lf 5973286981) (lf 5973286981)) (lf 8121147495) (lf 1106020)) (node (node (lf 2617548835) (lf 846754801445732366) (lf 2617548835) (lf 2617548835)) (lf 62127843434573) (lf 3260709) (lf 8926494820)) (node (node (lf 26941189349415) (lf 17180622868) (lf 26941189349415) (lf 26941189349415)) (lf 14698602703) (lf 3391851) (lf 8043708253324154880046))))))
set_option maxRecDepth 524288 in
private def p15727 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ae01e80ea81d300f407440e3805e038a04dc03b0135027e01d809e813b00ec04e40a1807602820cdc03f0335066601f8198833b00fc0ce42d780660b5a170c04105c10b8e02082e285bf010416f42e580820b9229ac51d0a69110621884408bd7189c2f745618c6615822e2c6330be9170631985c48b0b180c2c2457f8c0615fa2b4c6030ad116ce30185c08b4f180c2d945838c26160a2bac6130ae916362d3858c8afb169c2be45cb8bd6172a2bdc5eb0af511ee305847a8bc7182c30445d98c3618622cbc61b0b2d16b630d85f08b4b16942d645d58b4a17522e1c5a50b8516d62d285b48b2b178c2ca45878bc6161a2c0c5e30b0116ae31085aa89f7184427d45618c1a13ea026c5610099157e2af804c8ab3156402645578aae013227ac4a708622eaa141c2b902420a0427c851d050611e427a8473173618d431385d907b518c628e863084ff148413f42818a420a02292c51b0a4914ae28d852a87b3147c1ec43db8a3e0f6a1eac51f07a90f5e28f83d6886f10bc21b4765808a1d925e5c04317952fd624f8bf497d7127c5f54bdb839e2f6a2aec0470ab9023e065808e837701240dd4bb9808a2ee2604c4b5174d0bc602482f0833f011c0cf41a1808e06820d1c0470345069602381a485db012417642eb80920baa174c04905d1024601a8090814f010c05340ab808602aa078c04501e103d602280f481e7011407940a9808602a2051c0430145029602180a4812700d404940ef808a03ba0c8c0370321064e01b819285b300e416c4b6f8a362dba1b3c04306cd2bb62508aec80ff028c03e807f0911301e1fb8128980b2b9457e825d14550cbe013801f065d0d9e063836700fe0292601c043008e087a0eec4970316077229cc4b30a0a14e21b0c31d06fa0d82600c985040e2bd2488c91113da05045594bff822a05f2472c12d028223925fec9cb12520d6c4e448ef91de271c0a78ab297f72974510816112c12fe600b8019024d2fde3dd817110e92fd625f839509d52fce25785ed82f217b2312c431096614345f945e78bce18925f9c19708812fc624985278a36149a5f7c1d303ed2fb65f489b28b17182c2c54beb806a00e41cb83568a53146c2944b6b839a2daa2ddc60b0b752fa647188ed026a294a471c12d0282238a576c035006e08c40e781f695d712f42a04acb806e00e45658aed08662baa5f3c4bb089517ce30585f28ab7184c2ad804c97cb17c430d86288c3f17342b9c61f0ae517762fc85dc96e70f845b94be397c61f6c14b87d897c70a6c150880e97c3173c2b6c6210ad92f7e06b80ea8ecb044407745998c361662307c61b0c1e13ea2e8c6130ba1159630f85648ac718842b147558eaa1d4c03547638ec61d940354bdd878e118602684610ba504ae2e886130b7d04a6095801f02512f6e1188bd9898208822d1c2830b460f6a5d9c3ef02e210722f0c4cb1765168e2d185a70bc12f5e26185408baf148415985e8873f10741cf85d684d3143c13445c78c36171a2dec5eb0b792f562d385a297a7166c2fcc60b0bf12e5629082b317292f462cf8622979f0e941ea4bcd80d209022f3c6270bcd2e662188b98895f1414257853097970314052426981ce09a221fc2dd087d2ea62aa8ba8936b04cc0a289b4979327b40a18ab2978f0e541bc4bc386460d32147cbc3051d2f16230804c9787121c1ef459d8bc616721d9c3a507651806254853088f7180423d45518aa218925e0c4a1072e0d4a5cfc51f09322e7a5dfc1d509112ef631985d69753147c1ec83d708e22ea229bc51d0a6d2eee031806702e918c625a85368bd3142429a45558a3618c431a85550aa2188c2ec8bba8aa7154c2f44bbb87b211ac2924bb981b603d2299c4b70a3a142415e8532888710c42214bb7898a0b9c2284bb586462e8a5d9c2c30a8117f62aa85fd08f5177e2a985de976312641f28b738a3a149431185550bae18c45b94baf8c4e17625d6c32f004e049a5d5c45508812ea62798530974f141c29845b78c1616da303c6250c4e181a5d2c1790c092e8e2518b8e974314745cfc6310aaa188c1f28524973b12a45cdc51d0a652e465c8863084eb09d423d4b9985ba110a5cbc47b0bba182c3004b95849209fa298c51d0a612e4e2eb8b918c66188a2c7c60b0b1d15760cf84c703451186301855c83770b341754183806e06ec0c18192811f00d40f5808e888f111c244436f893e1182178c36f059e0ba2177c2f117220bbc1768369059a0d325c8c30906160d32178c36f05e12e3e0e98488971b13145c5c32309110a26092812705120f742444b89864a12225c3c11302e52e16185836907412e0e29e82c5058e0a24263821e95932b242688abe970307bc5bd4b7f96f6024425181f496fb03240b94b7b806a023a5bbc04716ed2de60dd80470306068a5bbc1a3002601aa2d7c61f0b5d14b628d83d90bae1554311852c8bcb147428482bf0a71167e319859e873f18cc2f243998732018c1cf4439885e125c21c4b75864a0f7a5b9c51d096a0c8429884f307a92dc60bc85e482d3039c0b44b6f89360a842934b6d8c6a168631385a096d7091413f4439831610e220dc37d083517fe28e85d70bb215542a886230c6a1494234853084eb189c2ff427384ea019413941798c6618c20bbc17700be05e2178c2cf05e1117e02f80650481117622e806908bd) (q (ReplayFast.packedGroup 6 0x29940968135151a240c08685b080f3018c179830f06320c6c18a8b0716122c2c58281050b5201e451545a986362c2c18a8b05061e2c1c165831916120bcc031801f075e16a42d78cb9197f0d641ad8cbe80f300bc665801f01b6299409a8903014602444b7833100f132de09c8b0c80f302d403c40eb996e240a04bc3af007a332c06a801f0ad615bc2d78573178a0b7c07580ad06b2025c65f4b8b804a064a2d4c0f9007a332c00f8319062a2c245828b8b0b52240a665c02504e62bf40d98acd034e064a664c1931599068e21d81a2998f045c13b4cc5833e2b92661c331198303240484cbf814a25ba65ec331066a02444814cbb82b6055c51580db14c932e617b82de8b3b16742bc4cb7814625ba060c0730182024265ac0750c190bee02082fa80f3010416585a480ef01dc03c848880e305840384cb3859610f417043b989420ee2643c0c116f516c601a80c900d50b5617a82cb05be086616a85ab0b6108461088219091116a617980630b52321c198809081d70ebc0754cb180ca019c2228464995f0c542334cad86ea0ba2655c3751755000e2d38bc500060b7a654c3a10736127c1aa46038c0622fc09888c8994f03e406b80e890f3116443c4ca5806e00d40fc417d819205f2651c017009e0242650cbc5191315bc0714c7580c2017c13d4b7980ce01a413d499d891a32224c4c4551109187e075861f0785220e22a88828d7f09b441846b982e21eda2afc36d09ed11861d283d6877308e42754311862203341a383a2848f157c11641bf8866095206fc0df048e095a0c1c32107b1043e25484fd173500fe01e803f128503c623083c2807f01044c7803f12da03c4222899d021e060c4be89650d7e265c1d389890d7224c2078c041131e00fc4b680f1034600940df899716f22594087897d0d7e26741878462837f044463a40f1807e25b45bc89650082263c0348065037e265c1dc82ed004e03c20dfc03f12da06fc4be81c1133a1afe28886bf04a224c235cc25108661ae264fc0cb16f50ec61d283b08517075c1454c9d88a2304c22447f987120e0c3fc4bff819e2ffa605c5091735189e31383e5181513be60e853089db0f8460f44e589de11f4276443f893e0e5c2724431886210fa4acc16712b1326e08680f0972714945c9861a993314041f083c10a4a176c2894c978bb6145a2e2c5c50c45325622d85129927093421b4c9185a610d22c9c6370bb2144a2b1c5630b25323e5cd847304fd0d7616e8c090c7216ec1ae4c89895213f422d8c89173505a615f816898db31b431b4c8d88b610d22f5c5eb0c2d182e254860b0a61322e22a8434852f0a5c2934c89974a134a051c07301822dec04884f7014616d619184cd18850d5e06b80e2869f0d5c23f834e821f043c0df82768b1316d42c44b8b805a02ec2ab436f8902121c1a942eb861e11141b78b8b05d5321e16582d4990b01941e84c8380be0f42640c0cd074131f663c83a298ab019462a400b81d2002c0cc4c31822a30c463e4c438946310a63fc41102f931f608a83d08ecb036c3b242fb85f6156a63dc069047d07d623f848703e931e61a18349091131de0d98031007a03f45e24c75877203c2639c075012131c6037809e89ef01cc06080a489e313c427b8c6f97362db413f400d978a01342bb85b501da003416f4c6d8bb214521d8c50107820ec230ec4fd0a2a187430a85f302f210d42348b9a98d72f9421a407180e20272634ca95163e106458d4c678bb218da0c6c17f0319319601c803506a1318e152849b0a553186064809298bf04340794c5d818602a262dc075024d01ee03d812698b312dc5cd4c5782c2256a62ac05f047d314e0ea829098a3036c0784c4f84860992626c4fd08e90b9e26282e70891312e18d84669893062c21b45e9857e17a2623c2c1188d17d614b85f4988f12dc29b4c45839e0882621c1cf091111d62928b910a690f5623a83d4988312d42f24c0b8932302a5e9c5ff1751143628681970c4a2f4c1314c3f823a30f62aa853498770a8c2944c398ac2188a61bc0e70a1e0eca61ac11101e530ce19184069863018c0bd4c2f85b20ea2616cb9307b109e608982788503046c1404c2b850a04a2077c10d01dd30a60e9828a984f13f460f4c258c6a15442924c2389261492610c07716f5307e2ff83d508d611c42928b910a6130765c885269837131c2244c19859a0ba260bc4c3061a0c6c2244c158986114422481c108cd304e0e0819e98232ebc1ea4c0f854614aa2d2c2d50b4a01322fdcac315760ebc51145f780f6028a2edc5510c2d172e08780ee8b7b115c28a43db86420e942fb85fb175e16f42e583db06c605841da45958b8e176a2afc5950abd30360ea828a815701ec0554c0b972614aa5efc0ed0ae6155a5e7c07b17952eae03d80a497430fac5bfc4990a492dae5c9852891cb12641f2862717261492471c0c7015118ce1db83d08c4f0e941f2831f07a918864b1815d1285186e19083d48c330c7c1ec422f8abe16541174613892614aa308c3c10a25168e06280a88a4314842d1407f808601fa306c03516fd10fe285843e8c17123c5d042ef80920bba29cc51d0a7118260a288e48c07050c47145f58a422daa2f8c03d17bd17be28f8bce8bd314742f44435885e10d20c7c031031d0636018818c85ab00cc16a408b805a022a076c03d01d9) (ReplayFast.packedGroup 6 0x32420e6c3e108e9066e08786370bb226742098c94831f03fc30f417f8c6e176428b86350b42165c14a8245039a0954237825702fe0eb42bc830882ff05fc0c7412185062db4090400d8a0600320c7c5870b02066c2ab818e88e70b9c440400d84920acc006852708e62e52226c4bb089930664e3814b13c930561368c4e982314f42a44b95801a16a2239c62308e6167c5ca4b8b893e00e401a835117150f561ea8c0b891e14921aac039006a0d520e5c29903951726012812487ab18a4311860f177a0f52221c4430b9110f6254843c8b2b039c08e83b30b2a0f5a220c197088110de27e8600856f01d466041cd856e12dc0e68c6e849710dc12585148bfb12e418e85fc845f0e041174c05896e13c2547c4b50a6111ee246847a945b2d345a98511165125c65478a2d02b625c25eac273167513ee542812d13fd11be28e846e88ef05e40874073872a01cc57e446f88de13ec3078bd50c6e323a237c47708dd2f4625484f0811701bc057808a88e31304238423b837a08ea5dfc4cb177d2f2e0318c7a8b0b2b1c4ff814112410a462c2829097530a1c2444b8b80ba00e401a80571952319257ec49f072a2bf25c4c9831476056c5594351872a0c8c1a84b19882e2c625c1c14d11bd2c3e1618c0c9617130c224407380e60de22c2c1d3055513fe09a88f6894f011c0248450833306642c285768883129c22c84ff08812c2625d8374960f04b45364b058986112a1edc2dd07b610c20fcc47f090e07e2581c037006a07ca57ec32306a52b9624f8b88959b31d45c3490d93ce24340a08aac869705340a78aac868b0d141a5848894cb29b4551812f121128ae62a80ce93af01dc04849af87e6049a4b7c0cb0125244623e8483069923be4b789af028a23ba2e1c97f155a056c51b404d860601342e1838e80cf018c033817291df26bc09c8a4e9197244447781450292232a4d7c9af026627024b7ca9513b204b453348ff819a0282067c0cf02e5087610e8bcb044918f62d58290888717e4221462f974e0e9460886348c4b1284275458f8b1e166a306c493086d17d61928ba28be30c7c1f28c2d184517961f4811d175114de636810e8a43115c3124471839e12842444121824214dc29a847308e213cc29045bf861e0ba22dec527172217a22d7c45b0afd16ae0108025024d14b618f83e50a591636044829f11fd077615081c9044e2dbc0ee858d0c5d16a660e8b9a852f0a5c5e885f4848b091414a82808aff09b428185148afb033463e42eb83820baa000c03d000110f6247843c89e313f4277435d896a0d72237c46f09e1072e12481ca8ab710ac0bb455981fe0d5a2abc4ff0b7907160e2819288db071465741c7838e331a18ac31505b111a62468c8c886312c4218430981f217c2039c073190d00fe01d803e84ff0c2460c41bb861206ea0e5c1cb056609fa21ecc2518150036234846d18dd000e06680928003003400180010aee03b2219c0c706da2eaa1e2c4cd06f10dd625084e8867b032c0504319982a1172040c08301021222075c0cd01d50c2e25f832305f7127c24442ed89320c7c1f2833c85cb303c1218c388447018c641421b8446121410d42e182d215f431e85e4812f025c1a642d7891a322a10cc0c3175507ee2f481690af618ea0c6c0c9014301d45bd409789462dec1a7404b85c22a34025807980ca01840b9404b8096036c5328cb713ad01c61ba84f6809728ac01e8079161e086458583070096275c0178ccb004a01c458383af031a2a3404b8b05014202b406480c301a20bec2ab890312de2c242b385af06b631c417281fd087a331204bc219161601e458783070096275c01782cb1716025c566835704a209e457e40a193ae007c0508b0903f603ae1a38090814301e458782191616012c4eb80eb00ce0282075c30719960bb2038ca2b003e01c4031830b06122c245828cbd01d6086458589d7007a01e45878307009600bc66580250ab216ac16b843319910bb601e802f05da0c6454642ed817a0bb218cc03d005e03ac63f80f081d702ec05a80ea80e3275c0c6807115190bb620c80f080e301c41d58a2b01432c3401e8079161e086458583070096275c0178ccb01aa007c00c8025029e240c05185b1019225bc0898b7b01222bf428883c50b9a174c2b98bc501da02d42bf8b090aba067c1a18c4280e328ac01e8079161e086458583070096275c0178ccb003e009c174835905da01c4050855b0b7e0da46568b0912de32ec5468b0d029e104c4818cc3071d028601380a085db009c01e8079161e086458583070096275c0178ccb0aee2f14050c2e906d232b458480b512dd01c601382ed05d20d64515803d00f22c3c10c8b0b060e012c4eb802f1996035401280e906d232b4584896f016a155c2b28071014229940fe819f15ca09845818b8316210b860c689d68433275c18c81a3884a05da025c9d701f228ac06d8a65009604d4481404b93ae04145858101151a012c07b8079161e007c00c8025019216c41868313062e2c1c5828b09059632fc6618219059632cc17081a315c915fe0868113180901e64eb807906332a340c6c145161901e64eb8079063228ac5c5818d03f7240c0a78b0c83e707cc24081fa831b03e45668ccb01aa007c00c80250b6203245bd81130c1a076c57e81cf04a2038c2b7857f031a331218cc01901b6))) (q (q (ReplayFast.packedGroup 6 0xd541a885a10f0e0b9c08d43558f2a1dec249887300ae00d401c805d0e7e2dcc3af832519520d3a157c011006a00e415784c115da0d441aa88730ef61e5439f849316e61d643af4355806a00e41a8878d0c7a0d5439b867d096a1ad415084f086ab00d401c83510f1a18f427e83550e6b144c1df83a886ab00d401c83510c2e18542a881790a4a0f841aa8ae5037a1cd23c6c77f0d0a1d040de86390be611d436042af80b60174233805900ae00d401c82af10e61e541d4834f16d20f441d083e107fe1d7a157c03700b601742338ae31402004427e878d0f1e1ddc24982af0d751e3601b8ae314021f7c30f878c8fbf004427e848f055e1aaa3c6c05900b609dc59e42af84a60944157475986aa2b92307c059007201741d483ff07a11126217860e80230044389421d8c7a2bb43bb40118022193208dc3d107510046386805900ae00440078173043a1b94092811b053a0aa401a8bec843b132c02c8057001e00e402d805d03aa0b0c1d485e108460f4420283b7014a0874110854f09c211245bb471594aa315c50c44ff939e13fc52e47119192271409789b28dc3041c4ef463d8926126c33f46278d9a1cfc13686b08c3f1b84360826d0f29121e01c83c9075108960238043090e120c112420f8aba31140cf419988b612a424984fd0c0218e4278820f0be6324a074c19901d1186e17b8bc4871f0cc4095c303071e04ac1e1461987fa13da271c4e30a9d1846308889907d22282308c3ef07c62272306c60d11260fa4448460d87ce0fc444e4607821a31422f7c7590ed20f843c645e7862e0f422eec3e907c60f9c44b45d787da0fbc44a45c581922e1a2dbc6fd08ea19ba2d0c4571311167e02180470449145e26a86070a2d163e14282a885730ae444642af855e14522c3c5ad0c522dba2c1c24f04a22b622c0c58113a6052446b4581828a053c47d4291958e2d9c20c8b62851b0a441464579882e10545af4575874a309a2b1c4bf0092010c1918bc6837b12d40de4265892612bc22a82650c71129e26184a68aaf056c55c835b1579139e1ad894080ff084403f40938122024c250807686ab121c2408354841b09a42c7820c88df1774237417f89ce177c1f4817e8a5b0f945bf452b8aa230ea290c2a109dd14661f78171155911be285846e88f710bc23d4517891e149a273c29b093618b41f4852a895728e40ad898088e325dc0ad8a3088df12c45cc4443874a141c60f43b185b60ec211dc54304750f6e22d845711010e062a18aea86c7115c21843418a7a2b1a19fc5010c210c0625d8c9c85fb127c1cb82ed864a0d32172c48706990a3e1f7828f17650ae6042883a855f176c293428f8bce308a140c2bf107109f615f882e84cf026442a425789fa10dc6338c9484ab118c272424988860ed2117c50b07b5083e27e8c6d086d07d61d78a7a837b13f429841af87c2308a0c2c1bd030a083c0cf41a98b760d8a005c5750b06002a0c4c1eb0679036608280d91941061e24f84e909ce0e5c2a4412391d6053c4e140e1864a125a042c88f01c2061c042854703ea210c1f783e910ee21ac1f98b750246062442f87bd01ea054407389aa81c30214444848f01c214920c4c0851112123c0708526830f213c1f88b7f01c318a42ec80e10afe2092070c085035d037e1d2861a810f18345f28c22810b09cc237808510ee15241f78b3a810b0924155846f04e607d4421808507d20fc4435884f07e60c941fa8b7510be2f043de84f7050a2ee40f580e717b628a4519893904121fda042c1f51086092415588250546090c23782730a06062442784990a5618ac31485b70b2e095c12a80e1010a21ac18f862710be037c043833f07020fe442b40df8a0611bc0fa884304e6209412482ab0312213c15184990a5618ac2db86290bb2090c2cb825704aa0384042886b030e037c2cc84110e2a1c4411780f10352099c0c7811d0a5908be281846f04e6209412482ab0312213c1518499192e14aa0c3c1870a320c1418082ec830f0bfc18182ec810b074c25084cf0e2a1c441fa8857010a08c40f587f7121204d453682850f7a0aec5954085863a061c0ed8aff03ee06c40428341067e0bf41174189872e06244358325178211c405182c703d61fdc4bd8b2b04122bfa0c4c4110546090c28d87150e2222cc598827d04ae0954070887f0926062417283a510be0f2459a830301e202ec05f890903d62bfa13ec5970c520ae46074249904a0a8c237827303ea210c12485491651092659383e910d60a3c1f9885f0f7a2ee40738a3083eb0034447829d03ea222424782810a4d07d6006888f09561f7c14e824904fa11bc41282a9055e1fdc238823103ea061c12a85970c522fc443f44ab853a126c29386230b3e12aa140c6230b3e0a02255c29905030a043de443f893e10fa157c2af001a209414b82b9892621fa090c2b902410d2e0a0834a83af075c31e449797d62e2a1a8c49f06a111d624b8c4888df09b4412443f872e13aa159c4cf0a9d08ee25e843e8427084c11d42b1975e17ba132c5e304c90a0612482b105010996255838309a5098e61185c50a41072e13687e0835f21fc22d8888801b00342eb417f823e1862006c17f053a00320bfc6350b42072c31b85d90b320acc2818249104609b42bf826504c606bc0bf43ad897e0de2141c56304590916274834d08a6) (ReplayFast.packedGroup 6 0x343448297001a1a2415a864c8317067c5f340e1832e2b2a044c0e1011105e60cf8b048237004438940e1806e093412789d4811300dc56b825313c50046008870c8057003402b8035006e016c25181d3047e07da008c02b0022133c297805900ae016c02e808906620e8c2a28467066a046c070887282370fac1c48b6281130224008872d0d5e066439140e188b61d8a044c05700ba0044267802b007200d41a783a106b20ea41df852f00b2016c2a283d108ce0eac0448b57170a0b545ae40898056004402c805700b6017408d845904ae1d8a015c03500720ea40df803907520efc01580110e5a095c391402b802200ac1f88c0a805700ac31181790c56178c2f98011091e12a428e800d0d0e1adc35e845b08d2043c26a84d30666080423d402b8c4605e420880e100560fd424380890ea2302439f40898c4605e421b8010805718a42ec862b0bc6004424784a9099e003401586910ebe190404484f109fa0eac26a84d30a261454114822b070e042c07840e181c2188c0bc86290bb2004400685330d3216bc35040e1802212a40e68bb10da20fe436640898c4605e400884a9174e1d1a008c089002203843b58ba10c4605e4006818b0d39038604480e1090e1d320c5c5330db5038600680890d3a12dc00881cd0eb60fd412f873c81130384008800d01121a1c3338699031600343338687006a00dc155858c81130384044867f0cd20a8c5f8862302f214cc335408981121adc5b7862302f214cc36b4089854a00440448bf10c4605e4299862b0b1600440e4849903be062c35340e180221264070817f03f20a5c35541f9894207e41498ca503a61b920fcc17f096e038400884990b5213f428486de81c3003413b8688802300441aa86e9006a00e41a881f90cee2fac070863d05cd07e601a803906a207e45f586fd092603841108277857a1b12110c00d053507e60fc84930df907e601a803704ee088431a85510a4e0a4c0fc849684ef13f413b435580221ca435d868109461ddc249835d06aa13f4442435d801a1a7415e86da86ab003434e84b7052e16a4373829303a63292173c67b16e619f214dc68f0d2a2dcc34840118e0a1aac006868916de188c0bc8533002109de01a80390e5a0d445f5835480230a8424d800d00222fac13b40118542126c006801104ef1cb4602868c80232dbc3118179006a00e41a8801106a908860068035007231645cd868d096a0d44347417f801a1a22043c6011722302a00ac4a909a900460de86cc801b0a6c00686c10efe062c043808900b200d401b805b04ee187c47e400d802a0044043829b093a076c0068be30a4e188c0bc817f0de60fd424386eb18121bba0bfc17f0dc900560088015053613f4043849d03b6004415282ab0a4e303431182ad02f214d210dc2210aba086a14dc015010e0034008852f00b601741d9847315da151c23382e706ba2ec41f2857505350b9e01a803916ae248c19d8b68853711d422b845b0f0a1d34173829a88eb1ce41fc874888e71a145d883e50cee15d41fc867887670054043800d002214bc02d805d0cde2bb42a3846707661bcc1fa86ea87670cc402b805d06b20e7419a848706ba097c3a4845b0e990d763bf845b0f1d097e60486350aa208761f88b7e802b1dec3ca8087092a00342438751002200545768683043a23943af421d890e1d4428383f50e7e12d429086bc802b00342438751010e004400a805b00ba221423384a9039a1d7c1fa873f05d20c741bf835d18361e1a0e6c31f07ca18ba043c00d006a00e404381cd0e59021e00680870e4600d401c81cc810f003401a8039010e07361d481bf88420d3a043c42f002213f40e683bf0792021c30a8623192a1ca457686730e622dbc35740878e3a004428e81790b82302438c83f50e3e0e941d985350ac2097c364400d801a0874374400d8dfa1c24043845708a600340df8059007201741d4860f07a20b9c3ab4439807a2f7a0dfc6fd0e12021c22d86f9043a015c02e839b037e2bb438241bf8022016401b805b08e606fc342874103160df413b861f15a506fe22d8011174218ac31486230be6165c0bc81bd05360a8421c86cd0c4e090c0df44738d621b0420dc1bd17222e82043c6f900221c2427e86fd043a11d420d8473037a19dc3a083eb010e062c3584475802214bc02b805b00ba2bb423383a30a9a0cd601a803912462d5c19a8b6488e7003438486fd0c1e19ec36986b308ea17ac2bf441b807218dc2ec8734801b0044006841b0e6e2ec43b7441b80b2017437e8709001a07341e883bf002213f420d85130c2e1544296876e8837114c22b82e70ecd073601c83a88243106c5b881bc801b1c3400886fd092a1c2427e805b00ba2ec44728b9f0c1607342f884af055a0464090829b001a2bb42338472801b1c24008866b001a314c336429b8e7a2bb433b41218dfa00442f88119092a1c2427e81cd173e19242d0800d053604843224649855a314a2d0c0110c9217a436142af82f210da10ec0110a5e152438686f900220abc22c821d0b42015c01a803900ba0e841a745a189821d64379421d802208742498b730dd50876008873916e6123c10e44598236114c01a803906a2183c27883e10aea16843a4877705ce11643b945a188a6116c22b847388e61d32278c75b08b61d4a08dc45300b200d401c805d0ef6)) (q (ReplayFast.packedGroup 6 0x56c4a54207840e05940ac81631269081e38a815702aa24ea002c207000909164ba835b162d06a60cb82dd03510836563813913a506a604c84b904d208342cd84790351038e07e80d7049e038a117c1050212042c4e1422b928e293c0ad8a0484532acc4f6812d14e903960728bfb02aa056c4a8422186060f1a10fc047038201aa108c80906fe2002101c03d01ae096c5ef420194d229fc2688a8683ff120423e859e83f30e5c21641df87d2110a0eec32b065a00320d0c3ed063e0e24074c11d02e20e7c1ec409b818632aa005c4050fd9001e27983e9034100160d5800b0ace026c002800701d107360ea821e837f01d409240298bba0654454400d801a00a2035c00d00d506865b583d6833718840b3815f144502a607f83af06b604aa020c041015105ee287817a80e712fc039419587c6175a0c5c4b1045d060624f824482ff0204144417b874a1652039c32300e505e627e8536823707a419e40a9817a186a00ec2a505461f62000c04300920074000840906520de425f87070df6007438b80010092010c2048329015205e425786390c6a17cc2a8817b02360d3416982d70f01046e38b864f02f212bc31a855102f618ec2a9811b0e6505ee1f78c0a82f300740248043000210241948379098a1c0a08dc38907da0682000c64f0df6000400e83ff02f21c841f6811a82f31bec00e83ff07c6046a090ca4b1336056c563411b80a2013c021804502f62fe40b88bfa81d7292c0b0899a814f055c4a04001803a0c8c053804900860de426284a501520d3416983c50ac61c5c1ac80010cb6197c32e866117e611a2000c3ab000203ac351869b086e17b423440eb80aa014c2318c470c7217cc075877508d21e22075cc470c72178c2fc85f30086141408d80eb0ef9046e246845509ea1354103899881d711a422086d88003015402984630092011c02180450d3e22043bc88850582115c5ad899916c22bec524861d05ee02d40cb819501fa0002053c01d0092010c1918379098a02a41a682d3078a158c38b80a70cb21db434b8769058214e431c85f300a2013c02980550ec611a443940a7803a0124021832306f213141e2856307fe1c5c05385ef0a0a0144027805300aa046c1f0875d0d261d54075876082371a943c087910f2e03ae160819a815311f423f8378803b00743c1801d0ee219943a2879b00a2013c0ba828f02e20fbc0bc811a803b1bec0c5801d015219440bf840d01d60efc090866082ff0fb432840a9803a196c0c586fb0cc602a432f82650cba0124023805300aa119c22740a9803a196c331849308160c940c58049008e127c1a682d30cc206f431c85f3086a114c22b844d0cb900760c5804902fe02a400e818106b6152455d4181808615244b14179808605e200ec6fb031605fc2058383003a0c94054811b0086105c0ad815d0832265431886350aa2060424f819d874e0d320c0c79118461de208dc11b082e01240218045126a0d6c50d411b8092010c02284e71481007600e86fb031605fc1c1872b0e4a046c206417982f2258208dc049008e03ac39783bf0236114c22b844d0e4d05fe37d8051009e01140ba8171143a05fc37d818b02b6059c318863b0aa6107c1df80eb081905fe37d804300a2013c0ba817112bd007637d818b096a14740248047003a010c02a833106fa0c7416c817f037e0d844c58969115e261c2dc85bb081a0ce416582f504ea18e41d581811882311c25782e30b1206720dfc37d02fe0cc402281bf147e0cec65188da837f0df40bf833100a2013c0ad8ca3037e0cec0bd8ab6837f0144027817b11e505fe021804502fd062e37d86530e76062c3a141a180860114521899102b610720c5c18b0c6a15441f78c22831717a4367417f948626440bcc051009e01240bd8556823713f42c98a8e81d7012402283bc81530144027817a814f195c1f08662814b0ddc1b8848880fb0d9c05480a507420e6c03e84c105f5027606285f7014a0c8c10840098ad2169c04e800905bd022607583a880c7000c04881ed00ed0176031806108c9016e017802d118101662478057874a0fa45c940398412081c579403792e625ac1028982806b27ac0a0890e805701d44d74013953e255c1ad8a9c8023096c653400f87fa0ba2006c00d0026016c02c811b0056114c007878f0efe11540bc878a801f003c37480110cde003434486ab037e077437e402b80b21c140bf800f0d5612b438686e9091e004433782a1044e145a008c00d00ae016c02c823f00560222007c0110dd605fc0df870d06fe124402b805d00b20044198839d0d5600dc01c851b001e149c292803506762b7412989f0806b00d401b88cf04a62402007c37f092212e418e805700ba01640088331073a046c007800d014e004c02d862b0c4616ec2f184d709a6114c0c5835f115e0b6c2fe8b0b03fe06844b4418b86fe1244006801300b6080c10385fd033e22c2008c01103161c4a0dfc0590e09062e20286ab0e1a146c02c83fd08061c1437786f90de61b141f083a50486143c1ea40e182be059c509408985522c0a02cc6ab00b6016413d870d0dfa1c240708453037e1b9404484e109ba062c33785870b6d062e01a803717dd0226070845301121b145f885db0afd038637e800d0026016c070818b0e01038600686890026016c21d81a10d8a09b407041bf8926) (ReplayFast.packedGroup 6 0x3b607c80ec8213040408442f5817a0bd20e1c1c30321036601780d881c325c4070893702ba255218cc0d107410c4646c814f13410b5645b814f1251096612d82591449074616a8310802b2e745d2801482630c640e8832b139e04c44de432b870e04fc4d641d1863207440a1836086330c644e2838713cd0c660e88aad025a29c2189c48f17a107760ee83de862323340a489f2825f04bc1ea831111be053c4d64311827a04e4460430d861a0d744e5430d86aa05040a28916807300e447f420d841a0c344e9420d828a0832008c58300210b9605a80bf12e90a6619c8332806b00d45584135950a27fc09a892081970a6414e87dc801f12ac558400d899e0c4c00680cb06220b9422e8bd70986003c18c8075024e2dec1fb82228633128c0bf400f8636009c126800f06310b96065800d0622133c63980611895032e189832b01961084212800d062201d464f833a8197032c195842107fa0034188831309460b94210842506760624194834681970c4c0068311065610842128c7301960cee1c482e9028a0d02195c311001a133c19580dd06920c5c64084c908060cec47f4349865603741118311001a02840cec4a303390cee2518b8f02510cae006822318e60c4218cc31b06310c461bf831304010c360a589ea841b054455842018b0216120d4c2bb035107460a883870272294a006c00d084a0c4c088c3c7041a27fc09989be81bb0c94619403989460794244400d86e2088c01c8b75080e0c8c26484cf03a20c5c19583d102220804188834901ba0032100cc31074d074601c8b75080e30c418984cf03a20cec2da830c83a3133c100400d8afa01dc61081d100190f56304812f0266052445f43c7841a04b40a28a84841b083452f43c5826a04dc487437996360de40598990877f2d8c4fb813914fd0e7e130825d16590e7651e8a2704b228d2147c39f073a055c147439d929e055449f423f80a608fa1cdc99314fe0584522436786ce0fc41b383e70f9503ae0758a84842b08542d1425784ae0e721bcc37916350dc602a805107a10d061a089da80ff0dc403f4201849a08021bfc4251861080610082e902660e221a0ca0109a227da196c157130903963d687af0f7623943d4403981ca108421283fd07ee0c4c61a8039074e13dc16f832d068100e6189803909ee0e6a01cc039040e0cb6306825706fe1ea2072c313044603941ef8c31065a02441cd40e586260392174cb63164613445b4425785d2095c4e543b383d625ba1a0c4fb06810ba6174839c85bf0a6c053814505bd08ae11583b302ae055449b43b392aa058450943a786260e6e2c0839a873f28744af816114b104be09784fe873b29f44fa812d15790ba60a281331371094e55f89f7025a29fa072c17705d1029e12980e5014e2fea1cdc12f158d0ba6014803993fe2b1c0968a84806f00e401b82e916250e265648a96870f05140a5813313650df6510816712c1051e1be83870296051a1c3c8e902a62a521becb0d151a0524481437994862cc457b8991000b03f400243678f820fa43df4339867227f40a0891e85a30b441b38149028a231219ac335125d0d9e482814113b1051e0a3890485d3082c57342e596160ba413f82e486c304dc52e425782722962002c25d0009094e0728a0e825f18244de812f11a504ee12b825302762e0c4d6406980d232121afc8dd028226a21aec8f3029e2af201cc039006d045e08b8b7907a10d56467814913e90a5614a82a310810b560a0814512290b4654a82d1138100a601483ef05a90d460b88abc869f07840f684888697025c0484347868e0d2c0a1814b13f90d2e5a7814513d10d1e55789d102a22b1217dc34b05f60d1c4608153139d0d2e1a581470286052c469434b921a05140a488c8868f05441a588f685f723b41a589c485d3305c17440fb81f60bea189c42305650b6618982d8867731545e583d085d32c1458582e9088d0ce60a2814911a90cd60a0814511750cce56288f9029e2742168c14f11d10036168800c86570edc1118b8485f70bec4d080fd1385093618d8467063201941264329865221e443e430d88be0c32018c02f006200b4461430d84462f341e8424d861a18ca0dac32306f106ce0da81b303722b7a103c24d040d0b9624082e48653116c44142078e2a081c4a28167140503ee08080fa85d30b3c17441b595aa06d459c431d807a0c7218fc97902ba24e2173c97514d20584517419b8336261455a815b14790a6e173829a863b00ec49a4315845e1b8217dc103020203e450a42e785ce055c0aa892485cf26840b08928849b081c126815f02ba24ca171c2e305ce0bd605d80b5116d0b9e47980af12bd0b8e05b80bd016222e216fca5f12c6058451140fb820e03ec4d1427b84f62c6458f427b8832105458d427784f609dc49242d78f72116c3d942d590920f9443042cb98d62fc2113c68b044e19c215ac9a31386056c49542a1946a29bc0b0897c85130404144429b924e26b40ad899e8423133c3fc82110ff50a5e1a38314851f056c50640ed81ae03b2144c10501f2287a084c0fb0212269a13dc15b02be269213bc15d125909d606683a2806700cc2d2427184d22bfc0d88ad484d306cc0db8ace83572bbc0d58b00802303e412d801104cb1674138425784a6051c301413b826e04ec460425397d21c42126ca0914aa)))) (q (q (ReplayFast.packedGroup 6 0xf742d5802903b200da066c0a317b205dc27580cd09ca0a4425d84530485079e0308223046a152425e8401080a2eb45d441b385d205441a0419997860d341ee840a83270d541ae415581b63144200812681f7064c0f94031806205dc09740d58f4a1ee413687a6814b0c5c052895702c22852052c15702aa24e204ecbf702e21e7c3dc87b50f66098c3d3403182ee0bec01881770a9e0802041c08307ba049a040c87710da0664438403786fa00da018c04b050a0a1c0bb82ab09420c6c25e8ba901020f742d5812701aa036c1f680a5088a101c19783ab03ee138c11b809d03ce08c4270830d05c60c4414c8387060a09cc19d803101f610540d98439033e09620fbc5ab094205dc16881f7038a0dd421982a706222f6c104879e814b0aac250804b063612f40408ba907ba049c06d8285050e05dc57e8405014a0c44072431b82ee15241004011946e25fc0b38010862721cc0cd87cd0f9e0c4c3e84311854e232c0af816706220df216ac209054f0c6c19382d4819b128425e89d7019a0ee2025c2a9009605dc09840cb95ea0e7c51e404b88c604a42a4840100960a9c065817705f6028447f8c7504460a9615282050881118e02582a7056705dc106404b82ee0aa402580698a9e0832025c463025205dc15482fb07ba30442a48401080614ec27b8bdb02ee0a5425081bf00ea0acc1a7804b00d20ea404482d309d20a9408bc453021321d4165886c80d305dc1e8811700d21104107810888c705dc154820c88bb11c454c43d193ca2cfc0a28aa686330dac18c427b804206420e8c3d103a227240a788f0806f00dc13d87a088b700e4006444595d6102a06ec1f1088a03744eb4387870e0f8c1f787ca8487081415c88190fe220c4121886e84c30984577443b887620420a9cb3b13c6053c485414d829a117409fc15302a2235a09bc45b026e04fc0a889be88bf074c610445d921e053c4f5445b94e627ac09c8b5088b30fac1f484559116208c1368838826f27fc542813716a1113e4ed8a97028a2c8a224c1391289111e09c8a5684eb09d458a8ae9041625d220ccbc9167d0de61f583e3040909ee1bc827b043d0dfe4f08aa302862c9a193c149028a22d213dc27b06fe10645238af9000a2cd20eccc1316120692063c49f064e0764063420590e61afc40c41098396081422341078212041a222c1e503e21222008c9e7164e004451b41cb8fc6072c3f943c78fce0fa43f2428994aa04e44e3422f86060bdc5ac412d825a051409989b6825b27cc0968a78843f25845458a211546001454a410785120f1c07f89a080bb087c222805c820304041178aa10206041c4e644478412259a220cb27153205144ee443b909609b44144437860603c2119c23310a5107e1a283a8867f23d40a789cc828327e4560814112350ac619f8c990c2e11ac158408789fa021a14ec00717a50a5614a880f053a208a20ec12d125d0e5e1cb888e881b2994206814902662382206c40d14a1105e20b841d028a04cc4d8441d960e278220bca51154604e44e144158246278455181411211048e09181450292231a206c13d11d50fb6097828511950fae40b882f04da219a1cbc2a310490d4e1cb849f06a505364908b51029a27fa1f2c91316aa053c4f743df837a2e4429443db87d2037c0cb846e84971764246845b049611221ebc321172e037a1eac02f048d0f460e88ab8846b08d42754371898208c4312420d841a0dc45a84005816600121e3c10905122732187c1ad036e2ba210fc30f1962087a1d3caa3139e09445444329865221ec1ed8884818b03144ab439582be059452e438981fe041408589a286ef297c4b18165156903165288165153501fe1bb80c509be01fa1c3c7cf07d21f1a1bec30906fa2e22069c0d30711000e066838700050dfe1bf89948713018c1a78387984231e21bfc991083225821b8c20d158e050c4ff427b84f631a4548841315250d760668c728693288455c83af15810a961a4837085230d74148429f8546206200ec01d0fba0a7c41140cb81961f6c152884086e32d2c5568419168d0d261a48415082e2d121b0c3ef07da21321afc39506162bf424281e10c490d762bc8ac308262afa1abc3ef07c621a21aac4d918f10d26555841315510d1e23f848309d50cee1af8a20842b085447184ea866b221441a826d103d0c6e19a896084ab31e4275424384860af42864235897608d412a40c786a61364244407d818e01f218bca071292056c5284309861205740ad8982861328ec0af8940846b0c6c18b84e4846720ac1368812836b12fc0da406b846608d40354239846e08e403542b38042172201cc4cf0a9e00e45ff82010312044213acc01040a08244b6416384ea0acc0b1816512850ace4a98167142109d64c28a3d02c229da126c24d12ba286c0b08a56849b09344a6815b141509360ab81551279002618480090aed070648c814f13ed067606d8c5a807300e40bb82b3099e06741e5827502220804639806108cd067601c81c1064a067415541c1856605dc01c84cf049a0cec62581c108b909361598039099e09d4126840a84eb05dc19d4039899e0acc0bb8275062e0ce4100834319020dac01c4275862e133c13a41c183822eda19cc177022109d613a820086672d54525816713350c560a282768203040418a42cb89260b2a195c0f906ad) (q (ReplayFast.packedGroup 6 0x14c02a80a917f200040e183a106d617d45bd8241023e011c11380e1050a051a023c0470086073208fc041009e015401c80a917f200041d083ff023205c43c9874f03f61b72054c0390082010c028804f02ea01142a682de810b006400b812500860144027804102ea011416f8051009e01040ba8043008a081c01c853d0a8901060e38019002e010c02280410846021409282de810b010421181c7041a010421181c700860114054817e8093006400b812f023e0492020c04103ce00e42a34041810a071c0248019002e010c02282df0bf601040cd812502b60a14090814b14710216042817f838e079c01c8043008a151c16f411f8086011409782fb050a0c42042cbf907e61bc201cc1c70032005c042812700220fd41f980390c9e1c2c3878019010a010c022837d055a047c62681210916108c0bf84bb03fd00e600c8085002e0044092804f07ba0fd41f9819706a6117c17e83450976047c0e7874b0a0a00e20e7c11f0a0e00e600c8085002e0044092804f07ba0fd41f9819706a6117c17e83450976129408f85310c7217e4381803903e5065e38783f1023e1944422871b0a0e12d429886350aa21c3c1f8811f010a04643658725032e0b8209dc143125d047e08f8716810b047c09d86e3010a1e6209dc6c704462dd43878043008a193c05383f1040e013c00b8091039e04ec33a8293093616f2111c043008a193c053870f07d21bd20e7c11f039e0b1a110c4110021047e08f801082e305c437d411f894e012400c801707ee0fec1fe8543024e08840f3865d0caa194c325865705ba047c53d41e7894e0fdc1fd83fd03cd08861fb83fd07f6129c38781f703ce191c32e86550ca6190c1ed865683cf013c0288173002e006409381e70e061bc416e86ec843f12f424441cf839e08c42608c0283ff012402180450e061bc4376834905ba26340ad8a4083ef0b0c0fb416b81fa05aa0fbc22503fe2efa0f9c3f507e61bb421886f083cf012402180450499043e27e8593021d076640a882d04da21720dcc87d103609b441941ad816a02ec4a284f711bd066655a832d14ed0106020897d009e06645c38962833324c40a2899a808306e4498804512860104023819901da03f44b681ad04c9071e028804f02e5070e027805507460002020c0410373013c00b893104a2093c4b28981170222f40dac14f133501060228943038601042b781b8808301244c7899305ee011c02281990c7e250c1d7899712da06b407e803f00822f144b184250daa0e141c6838b0d9e1b740da86ca838701144a18049131e0ebc4cb83ab00a210842f341b9865624c20b5c1ad04ba10e2018c37304fd00260188a97001205da077c0db01dd0026004844e81ef17441e140e380460b3c1a5400981c62c8c00489da81c7028c48389db029e2c8a004c14f120e00245be408d86d209fa018c16b089d00260048429163900260328411021a28bc08a8b2113b6044c07b80c912ea0b941818031162e09141d7800905ce0adc02ec331011900c659089db06060b940178b01145e00fc0df8ad100ba15ac2b78571006215cc5e285d506620884639826f05ce329a02ec0e316222e040f7827a80630c0c580856f0b662f141c880310372133c02e8b24837f035c63b8251191106ee05382850b8501de24f8323097e2fd403b834f193d01ce1af80728357132c2a041a9899a131c0dd419992da09744a1419381ce064a0cbc14b17e1064e2818c14832311dc3024183823a060a026c0bf009903a608e80e90aaa17a441b41558546205a003c0071879025e25982dd0352039c0cb84f9012d045e0af8a3282130fe43d540e989fa17fc2f240dd83622932066cbb9033502a6142819a81431eec15187a480270ab4009409d88520c6204bc50b0491023605a80a881130f8c0744081844e1c1a034c1ef0385018602a804f0745012e06d81be80731bfc38584570e0500de1ce825b04c100c618781aa80270ddc0af815912a50046025801106723044146401182ee004c034801302ee00c402580a3007230442a4828b097a00dc614833d014200740308191002231d4152401182ee1d94139822308820f44200837904d2004201cc013056500de47f835d03a631e2009c177006201d402580a305260a141558037011a004c2a78089010200e4148854f17ae05dc3d8819b01b6020c04b82d306520422040c0310146004c044854f02ee00e414888731032020443a40398062028c00980390113153c0258285052605dc3b2819b0f6e116c0bb854f03361edc3dd87b906261ef41f78086802700c401b804b050e004c0448549097a107a044c013009600dc1438031055607c40c4829302ee095425e808909ca066414882d3022d02260098039806201d40444013809600dc143830b00620624051828517b20aac04681f102ee1d9401c81930a9212f427485f501ba071c2d583b703b20c04009835702ee0df404e821e802705dc10287b1056a0df40a280130c2100e65ec8255097a066c13980d5165a1e7c3de82bd0f4d00de01882ab03de0624025828502ee028c639835d00be02b463a80370a9e00fc01c810105221ec443a86f71092066c1f88c5104e22d9c5b183ab086d00e63b282230072066c3db4037806231cc02f8c7506ba0aac0f8818900960a14143817700ea028c5ec81e7019a152425e81551752) (ReplayFast.packedGroup 6 0x23609c89ab02c224c2045c03f017e2a0c4df8a6f005e0414043c1b7086d020e05789bf029e239a03ec111021a001203bc3e901d100ae0158a1512ae059c54d40658952064426940598a8e00dc2a740498156003a013c0f301ea01940138025033e01f2021c3bd081d00f61f483f3107900e6215812e806f150c01b83fd07f60fdc19a823307d6076402c8454806f10ac01b82730a7a00e400b83f70086255c54d8167007a2852021c3f7005600f60ce8414807300dc139853d002e03140248a6b02ae25e201bc2730c321052015c31f02b6045a009c0130331006e06d8607021a00aa00bc0170f7201dc02187af00361eb42ba87ba8037005c3dc80770a5e1eec050803707be04242a440178f7a00063dd803d0f6e12f40008043005a039400d8543002d006e01687ad0f62006c3dc403781aa2f52016c3fb0021005e0fc8083002e033a00dc043006e1eba000c03d0f6e006c11087b107920f3c3dd87ad00721ef42a18077000200b201cc2210f621eec1e487ad0086077c3d74037806e114c01c403780861ebc01c87b3035e115c31487b50b8e0ec4585401b80861ebc1e583cd0f5a1ec43dc87b30036305c3da87bb08ae00e200dc3cb00860f342044001807a1edc25e80430f5e10fc00d80010f3a1e7c1fe849b03921eac25c87b3085e00da03bc0430f5e0fa43dd403d8f720044043862300ee18a43d2803d07f61eb201ec0430f5e147c1d28501007a1eca016c02d0f51021e3dd848f00861ebc1f4852480ef0abc3de4043808601be1fb80108087010c3db87bd00de1ec43dd83ef010e1ee2037c06f0086151c04d406f8526010c3db87bb091e1ef425483f30f5a141c27740438f761ef43dc80430f5201bc3d581bd0c7217cc2fc87b3092601dc1f982fd0f5a0b4c13f8363086a1ed422984bb089a061c0c28ae480ef1ee43de87ab037a18d42a887b318460fbc3d8406f87ea2bf42a480768087010c1fa801080871ee43de87ab08361ec41f9825f0f5900b61fb83fb0f5e23943d64017884a10ac3dc87bb005a1ea41f8801716cd00b621283a905a610ac0168b670f6602843dd8425085210ac1f48003011a0b2c3d784a300860b5c22b832509121edc25d87b4805b10941d487b305a6044c21580a10f7610a400b83e900060b2c3d784530a220b5c5ba81530f6e062427240178856044c08a87b907520b4c3dd80a10f66124c309862b0be610d42888b3a800b156c0b9806700f2005c00280cf02a602a400480c3007e034405680b1016e01bc01681b7029a0aac2c781db07ca0824116808b0b22159404f80b9066e070205cc1b713fe2d8c081837b048d02de0da89308163002401f8919117a235c081802f036e05dc212814d123a0aac2c7830303b6244c1048246815302a409a80af827a04e446b40a9937e239c0a78134813b22941f488a681370284001408b81720824141808a812705dc21283a8811b2d9c4fd814f027224740c68a82810b2cfc51b816712fd020e2a1843e8103219c0de885080fb11442df844a80e31ebc41780e710b101ae214801080c7014c16a82d080c303f40df4055809e1062029c3ed05f500f62d6824a806f147c1eb403593fe093c59d4033806e032a007c0a3025e05dc2158134800b31d40b94003800a000c02a8ab080070014056800f130202d405780b31692243c58884290066000c5dd809c8007000c03181e118f100ce26d80930686034a007c0a3000a243c05d8b4906da10a45dd807c800b0834002841102ed00160418b4d00c228e400783af168600cc002803513d601c404d806a8067020c5a6806114720ebc5a183ab06060bfc0404005801e0eac0418061041a26045a68a39075e2d0c4f580f9005e00f40298b29037e2b6c002816114e6053415b818d02360cc425181e300120bbc5c681b704fe2f745a08a2d00660b242df400593d6018451c80f9001e26041d58083041a014c59481bf15b62d341d78b43005e00f43d88429026e053406482b7031a046c25181e300120bbc5c681b7000a09fc5ee8af101c624441758a2c80a717140a6400f81062d340308a3913d6035c0298085011a069c0c780a904f2003a054c0a3029902360298083169a018451c89eb01f200bc01e80f0810b014c0418b4d00c228e44f580f9005e00f40788b2901062d340308a3913d603e41e185cd0b9e15cc2b680ed04d61562029c083169a0c0c17f830700a62d245a08b53052e0532040c0811691020e1068425056500d60518034810302345a0406b878a29ca030c13701de0832015c02b02f9015605e80b701622d24487855f1301014e17c82ff16860b345a0405184ee271a027cc19028a05445534049818a05640af8948808f0a7c43a4045823a0fa4230404383ca0dba020c229136a0a2201cc3e105610006000806a8037000411c40198002077200bc5b10003193c01c8051009e006400b8043008a014c02a804102ea021400081f700360e841b5836500c2100c5d18127047a0204115401b80a2013c0208175002e006c5bd804880370004028804f008205d40218045008e020c29e82df000214fc042804f002e006c0298bf9050a17d404880fa810702140e9800100a2013c02081750032005c0218045040e020c024834b19460d1429d819a808f021400081f7009e00e411f4001810a0144027804102ea00e400b8043008a))) (q (q (ReplayFast.packedGroup 6 0x661618013806e06ac1c08019002600dc5eb83fb07fa0fdc00d88348033004c01b8bd707f60ff41e980210052008c00c88a28047026401188ad07d20092014c3d3101600661f4811d00920ccc54286070031008e1e9809900460274012c0491335008e04b8834804300dc0098bd707f60ff43d187d50fa61f0c3e283e900922d544cd820b08de037a00dc0210f91004e00b803707f600341fb83fd01022f5c00d801317720ccc01181d71456069413a83c7159a00ca011c03707f600341fe8081180e006a010c8a5100e226c04b88aa80270334009401f965a25f40b38a348037004c62f81628033020c00940158a1210f4087817900ca0054137810b08260132007c3ef158d002609b811101520ecc63080c9018200240f78091007e008c049800f150a27fc4cd8ae1016606c400d82d913fe2d9c06c82f3185d003e054811101920244010801f0032024c09b8c6103e20ecc00480c1032a00a400784250852326c1b383bf13ae2e1c04680311422022c0fa8a82803709445668b3a800f005c00784270856108c1fc83f30822006c003803d09ee00940b7816d005e04cc0a2825705360eac1dd8040805f13dc00f83ab00f200ec0ab813104e6023c01a402587e60fe4007842b084e006c01e84f7004a029c03c8abd14ba0eec08e8ab906b62142012c3f307f2003c2158427003600f427b8025023a04e414d83bb17fa2142012c3f9007a13dc003801f004a006c00784270856108c1d58411128a296452d803b016a04c44d6808f005e04144778437036e06c452880691499001e1fc800f000e006c27b8038800f006c00381fd001e109c215842307f20fcc208803d0086029c03c83bb04ae04c411780b50b96040415581db03d607bc4778271009e297455c83a7023a0d6c413404f8076055c1ea89bc80870eac021813302de05b40a28257009e0106028804113760e3c306404f828a0eec14d404380860eec147804f02720a6a027c3ab14b606b41818a0301fe0c74098829b005e03c415581eb03de037411540438756010c4a28a5714b2296c0d6835b0c1a0cc409581051359010e09c829b0b96116420b403d803600e4007401b800e00f402983f307f21834198812903aa003c213842b08460fec1d584110752013c06d8043020e06a420f830d003604ac0568bab05e9013e094812700ea013a029c03d07e604a400381fd001e109c21584230756104402d83bb033a036c1868141024e01ec02982f5045e01b403c815f013e273c2b3810501ed016e1f9800f08560fe4211842700b60df4615803d046609cc1bf403d87e6003c213842b08460fec1fc803d00c6046419083d90bbe18ec030812900b60df403e82ad0c620e5a02dc129075613dc5d58bcf015a0b440838053061a0cec0a08c7502ba0c0c20a89cf00b606dc101407d83760df2031c03d07e6003c215842700c20fe413983eb06fe2a8c20a8c2b09ee0c2201ec06307d20fcc1f88007001e10ac21183fb00b221ac094827d007a211a031c3f300c621a2030c3bb033a036c0e8830d00f60d6c030406387e6001c007842b08460fec44783e70252213402c8281007b0754260841f00a5001e01e87f507e600f400383e90fdd010604a825706b604b42238bfc800f00f4007842708560fec1fc83f3009201e402080a7072a0eec12b81310526001c1ad812d1571001e3ff8803100a0474003404187e6003c21583f9009201e401e842707f6046402083bb033a074418682fb06b60a4c3ff8803053a2012020c00f08560fe40248040807b003c21583f907e600f4024806300f3258403c812900c20df409d81ba80f3258420e895080c70fe401e83fb07e60264031811d113e227462386350a56209a031c3f9007a0fec1f9809910ae214442a8555188d0106020837c809f031c02c403d807a01061fd82c6807b003c21583fb07f2013c2d1803d0082018c028403d801e10ac1fd83f907e604a401e818900a60a9c031c2c10132215a01ec00f08560fec02a82bb058200f441f404f801e10ac1fc83f3009e018c094804111de00e410484f700a1018e04d8063033a0104477820900a301e40a28448809f003c21583f3010e311c16086350aa201441f4804f052601f2028c3f9001e10ac04382c1013601440a2826712b5026e27b80ab025d021e1fd888f07e60fec1f4886a8103238c62e842c80f324a4099892680c306741534035950225444de8a7d14da299c08580b5005e021a00dc33f028a0524468400f87f20fcc208800f002e01840418429084a01e401a801b029900d603c800301060eac0408a4b16ce2d8c181814d0b8a00d44ff80ff07862f841954081800608641f38151027e16ac1d5818d019227ec4fb89ab12622e1c1c48303016a278c1e185d30b6631dc1c889d5038a07a41a04079810608642d5812918560a1c04d8189031a0674064807906662e1c10d820f0101026e04180ef1856086419983e9159a11540a940838106000c615820109ee06740cd408385260832030c3f300c221a2040c27500660f1a030c3f302aa0fe41f98061010218d42a8807d97e2218a030c3f307f621aa007c01700fa018400780ea80c301f41fc83ab0106104427b803f02c60b7c214842501920e6c5c3808d150629bc5088953060602d408580c9026e26fc01780d701e201840b581b714c2298c00481ef0425) (ReplayFast.packedGroup 5 0x8e5e182ed081d00564be8b2d003e05940af8a6f01de2a92004c00500be00246398285029900360068014804300840bb401580220094094801505520fd414a801705f6015402580a300460c544ac8a16802b0aa414a8015058900961548131001b0aa40bb842b0019005629e8002801700a4008800b07ee0faa005c029002200dc1fd80150006009421d800b055100a600884550572035403b83eb07ea0fcc11981d9181218d431d85510af6087421d8b75023206e45f88c230546052c0b4880c8003133c000400f843e003a013c371001d006e1a3800e8033133c23640138942003a005c0d508aa002c25e801300320ff401b849f042a072c119809907d2266a00ac45503b2009c410880d01aa005410283e1078205ea00ac29303b20a540138029087600540058b0f0396127c25e880d01aa039c009803704760ff410a84530466062c04c801b1039005622a81d9004e203406a80e7104200a428086ad0d520e941e982b909da110c2f482050a4618e431b85f30b8e30dc1da851105b6103c06a82bf087611541ac8323072600540dc800f00e612fc0c0807f075900a64728454804f0a8c22a402588aa0fec47281d8801b0a540014001804a0004005800d001e00a401682c3004d00b6000828c8053100c146800d0586002c0078399042214f40bb8252804b004c1fe8024800300b40178001004b0fdc00682c3004a00a2000c02d005e0a14161800b001a003c1cc8211000205dc5548bf7002e14643f84001805a00bc161800b001a003c108839902ee0004023836106a100be14283fd02ee00ba013c027000100be29e820c805b004c00840278fe21fbc0d087e88017002c02c85e0801700441fb800d0fea009c01484c9176a003400b87ef005200343eb8c630c462ef4022800a805300340078029091e00b401780170062177c3168c0f0fc100c60068183008a200400387fc805f00343f7402d801a1fbc007800d0fd60c841c18089002d00a600687f4804f01bc02c85e1001a00963f783e90fe9008e59f8a37010a057410c8aac801b003401b8010801b004400b83fd001e00b400681fd010209cc011845504ce25f2011c1fd001e00b400683fd002e008c247808100260094142800305460fdc40b881500ae204a012cc5f04e60fdc07583e908b201c451a402387ee020c088400f80462224008800f110e0fa400b800f07a6009401b8003002630ac08e8a84804b221c151881e8047005c41a8509057e003c44383e9187d003e0088865002e0fdc442800f106a222415f85e90c6e166442d8193103d003e432840107e6152c438888702ee1ae400740218856000a00dc0271285)) (q (ReplayFast.packedGroup 3 0xc0008013001e0bc459b897d146a2ccc004805d165d000e002801900d6004421582730016001c00181d3058e085c0a9800903da0d140114005801609cc00c8011085600540038c5f003e005a001c019000a04340bb82730016005c215806b002a000c15040158146054a001c2730016005c0e980030026009c00d800f058e0052001c2730016005c0e980010006163c00f401984e6002c00b8011000e00640148025154600b4015828508ba054415a402d8146048a014c017014a028c2064025802e105420b80a300560ad4142814308e100665dc84168007000c003820d029a01ac06482b7196a128c01180190365) (ReplayFast.packedGroup 1 0xc006800105560074010400380320032000c1d30022001c208800b04e6006403381a3085601ac62f8015000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15727 : (runProg 6 (evenMask 217) (s15727,get4 s15727 0) p15727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h74 h78 h79 h91 h96 h106 h110 h111 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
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
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s15727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5261,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1131,(R (R Z7172 u64 64) u74 74),Z1131,Z1131⟩,(R u111 Z2439 111),Z3806⟩,⟨⟨(R u65 Z218 65),(R (R Z5643 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1470,(R Z7388 u110 110),Z1470,Z1470⟩,(R u117 Z2741 117),Z4174⟩,⟨⟨(R u4 Z557 4),Z6800,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1834 4),(R Z7642 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3002 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z7000 u64 64),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2034,Z3495,(R (R Z4688 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1179,(R Z7198 u110 110),Z1179,Z1179⟩,(R u111 Z2485 111),Z3868⟩,⟨⟨Z306,(R Z5736 u126 126),Z306,Z306⟩,⟨Z1518,Z7439,Z1518,Z1518⟩,(R u117 Z2783 117),(R Z4242 u124 124)⟩,⟨⟨Z615,(R (R Z6880 u64 64) u110 110),Z615,Z615⟩,⟨(R u53 Z1885 53),(R Z7681 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 (R u53 Z3123 53) 57),Z4484⟩,⟨⟨Z966,(R Z7038 u74 74),Z966,Z966⟩,Z2081,Z3591,(R Z4930 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1234 u96 96),(R Z7274 u110 110),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2635,Z3943⟩,⟨⟨(R u68 Z361 68),(R Z6733 u74 74),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1573,(R Z7479 u110 110),Z1573,Z1573⟩,(R u117 Z2836 117),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u14 Z663 14),(R Z6913 u110 110),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1949,(R Z7747 u64 64),Z1949,Z1949⟩,(R (R Z3259 u123 123) u125 125),(R Z4546 u126 126)⟩,⟨⟨(R u68 Z1006 68),(R Z7070 u74 74),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2248,Z3692,(R (R Z5000 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5625 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1358,(R Z7319 u64 64),Z1358,Z1358⟩,(R Z2715 u114 114),(R (R Z4112 u79 79) u124 124)⟩,⟨⟨(R u14 Z452 14),Z6768,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1788,(R (R Z7563 u64 64) u110 110),Z1788,Z1788⟩,Z2903,(R (R Z4362 u91 91) u126 126)⟩,⟨⟨Z716,(R Z6942 u110 110),Z716,Z716⟩,⟨(R Z2001 u47 47),(R Z7838 u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3359,(R Z4640 u124 124)⟩,⟨⟨Z1105,(R (R Z7124 u74 74) u110 110),Z1105,Z1105⟩,Z2351,Z3741,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5294,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1137,Z7179,Z1137,Z1137⟩,(R u111 (R Z2450 u79 79) 111),Z3829⟩,⟨⟨(R u14 Z248 14),(R (R Z5649 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1487,(R Z7407 u110 110),Z1487,Z1487⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R Z6835 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1848 68),Z7646,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z3012 57),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨Z879,(R Z7015 u64 64),Z879,Z879⟩,Z2044,Z3506,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1189,Z7227,Z1189,Z1189⟩,(R u111 Z2489 111),Z3876⟩,⟨⟨(R Z332 u79 79),(R Z5821 u126 126),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z7447,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u53 Z2808 53),(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6886 u74 74),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u117 Z1911 117),(R Z7696 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3181 u58 58) u64 64),Z4498⟩,⟨⟨(R u4 Z973 4),(R (R Z7049 u74 74) u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),Z3632,(R (R (R Z4979 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5591 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1248 57),(R Z7288 u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2660 u113 113) u123 123),(R Z4066 u79 79)⟩,⟨⟨(R u68 Z371 68),(R Z6738 u74 74),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1659,(R Z7488 u64 64),Z1659,Z1659⟩,(R u117 Z2846 117),(R Z4322 u91 91)⟩,⟨⟨(R u14 Z667 14),Z6921,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1966,(R Z7758 u64 64),Z1966,Z1966⟩,(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z4598 u114 114)⟩,⟨⟨(R u53 Z1027 53),(R Z7075 u74 74),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 Z2269 106),Z3721,(R Z5032 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5630 u32 32) u96 96) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1367,(R Z7342 u64 64),Z1367,Z1367⟩,(R u53 Z2721 53),(R Z4126 u90 90)⟩,⟨⟨Z514,Z6781,Z514,Z514⟩,⟨Z1813,(R Z7577 u64 64),Z1813,Z1813⟩,Z2908,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R Z728 u47 47),Z6965,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u111 Z2008 111),(R (R Z7851 u64 64) u110 110),(R u111 Z2008 111),(R u111 Z2008 111)⟩,Z3386,Z4656⟩,⟨⟨Z1114,(R Z7135 u74 74),Z1114,Z1114⟩,(R u14 Z2358 14),Z3762,(R (R Z5235 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z7187 u64 64),Z1158,Z1158⟩,Z2454,Z3841⟩,⟨⟨(R Z276 u78 78),Z5655,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7428,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2756 53),Z4222⟩,⟨⟨(R u68 Z581 68),(R Z6852 u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1857 68),(R Z7651 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3072,(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R Z911 u90 90),(R Z7023 u110 110),(R Z911 u90 90),(R Z911 u90 90)⟩,Z2056,Z3545,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1212,Z7238,Z1212,Z1212⟩,(R u57 (R u53 Z2518 53) 57),Z3880⟩,⟨⟨(R u4 Z339 4),Z6425,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1565,(R Z7452 u64 64),Z1565,Z1565⟩,(R u53 Z2818 53),(R Z4270 u90 90)⟩,⟨⟨(R u14 Z655 14),(R (R Z6900 u64 64) u74 74),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1924,(R Z7719 u110 110),Z1924,Z1924⟩,(R (R Z3232 u47 47) u64 64),(R Z4506 u126 126)⟩,⟨⟨(R u4 Z982 4),(R Z7057 u74 74),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2210 u47 47),Z3644,(R (R (R Z4984 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5600 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,Z7296,Z1302,Z1302⟩,(R (R Z2665 u113 113) u123 123),(R Z4076 u79 79)⟩,⟨⟨(R u68 Z378 68),(R Z6743 u74 74),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7511 u64 64),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2878,(R Z4334 u91 91)⟩,⟨⟨(R u14 Z671 14),(R Z6928 u110 110),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1973,(R (R Z7765 u64 64) u110 110),Z1973,Z1973⟩,Z3331,(R Z4610 u124 124)⟩,⟨⟨(R u117 Z1056 117),(R Z7080 u74 74),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2293 u124 124),Z3727,(R Z5041 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5634 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1415 u32 32),(R Z7358 u110 110),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2728 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R Z543 u91 91),Z6786,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1817,(R Z7596 u64 64),Z1817,Z1817⟩,(R u57 Z2920 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u14 Z762 14),Z6973,(R u14 Z762 14),(R u14 Z762 14)⟩,(R u111 Z2018 111),Z3420,Z4672⟩,⟨⟨Z1122,(R Z7146 u74 74),Z1122,Z1122⟩,(R u14 Z2368 14),Z3778,(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,Z7193,Z1165,Z1165⟩,Z2472,Z3860⟩,⟨⟨Z301,Z5725,Z301,Z301⟩,⟨(R u14 Z1508 14),Z7434,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R u53 Z2761 53),(R Z4230 u114 114)⟩,⟨⟨Z599,(R Z6873 u64 64),Z599,Z599⟩,⟨(R u68 Z1863 68),Z7673,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z3076 u58 58),Z4470⟩,⟨⟨Z938,(R Z7032 u110 110),Z938,Z938⟩,Z2077,Z3575,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1224,(R Z7256 u64 64),Z1224,Z1224⟩,(R Z2585 u58 58),Z3884⟩,⟨⟨(R u4 Z346 4),Z6725,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1569,(R Z7470 u110 110),Z1569,Z1569⟩,(R u53 Z2822 53),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u14 Z659 14),Z6906,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1941,(R Z7728 u110 110),Z1941,Z1941⟩,(R Z3237 u47 47),(R Z4530 u114 114)⟩,⟨⟨(R u4 Z990 4),(R Z7062 u74 74),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2224,Z3682,(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5617 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1346,Z7301,Z1346,Z1346⟩,Z2671,(R Z4096 u79 79)⟩,⟨⟨(R u1 Z392 1),Z6749,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1761 u114 114),(R Z7527 u110 110),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2893,(R (R Z4348 u91 91) u114 114)⟩,⟨⟨Z708,Z6936,Z708,Z708⟩,⟨Z1977,(R Z7823 u110 110),Z1977,Z1977⟩,Z3352,Z4632⟩,⟨⟨(R u117 Z1069 117),(R (R Z7114 u74 74) u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2319 u47 47),Z3735,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z7379 u110 110),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u53 Z2735 53),Z4154⟩,⟨⟨(R u4 Z548 4),Z6791,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1827 4),(R Z7623 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2928 57),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6983,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z2026,Z3428,(R Z4680 u114 114)⟩,⟨⟨Z1127,(R (R Z7163 u74 74) u110 110),Z1127,Z1127⟩,(R u111 Z2432 111),Z3789,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5266 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1132,Z7173,Z1132,Z1132⟩,(R u111 Z2441 111),Z3823⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1471,(R Z7391 u64 64),Z1471,Z1471⟩,(R u117 Z2744 117),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z560 4),Z6819,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1836 4),Z7643,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3003 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z7005 u110 110),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2038,Z3501,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1180,(R Z7201 u64 64),Z1180,Z1180⟩,(R u111 Z2486 111),Z3873⟩,⟨⟨(R Z328 u79 79),(R Z5748 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u14 Z1519 14),(R Z7440 u110 110),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u117 Z2789 117),(R Z4244 u124 124)⟩,⟨⟨Z644,(R Z6883 u64 64),Z644,Z644⟩,⟨(R u117 Z1900 117),(R (R Z7684 u64 64) u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3178,(R Z4490 u114 114)⟩,⟨⟨(R Z967 u91 91),(R Z7042 u74 74),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2082,Z3596,(R Z4933 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5520 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1239 57),(R Z7279 u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2639,(R Z4056 u79 79)⟩,⟨⟨(R u68 Z365 68),(R Z6734 u74 74),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1594,(R Z7482 u64 64),Z1594,Z1594⟩,(R u117 Z2843 117),(R Z4314 u91 91)⟩,⟨⟨(R u14 Z664 14),(R Z6916 u64 64),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1954,(R Z7753 u64 64),Z1954,Z1954⟩,Z3298,(R Z4548 u126 126)⟩,⟨⟨(R u68 Z1010 68),(R Z7071 u74 74),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2264 u42 42),Z3696,(R Z5008 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1363,(R Z7331 u64 64),Z1363,Z1363⟩,(R (R Z2716 u114 114) u124 124),(R (R Z4116 u79 79) u126 126)⟩,⟨⟨(R Z464 u42 42),Z6769,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1789,(R Z7566 u64 64),Z1789,Z1789⟩,Z2905,(R Z4368 u91 91)⟩,⟨⟨Z717,(R Z6945 u64 64),Z717,Z717⟩,⟨(R Z2003 u47 47),(R (R Z7839 u64 64) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3373,(R Z4650 u114 114)⟩,⟨⟨Z1108,(R (R Z7127 u64 64) u74 74),Z1108,Z1108⟩,(R u14 Z2352 14),Z3756,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5308 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,Z7181,Z1146,Z1146⟩,(R u111 (R Z2451 u79 79) 111),Z3830⟩,⟨⟨Z251,(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126),Z251,Z251⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7419 u110 110),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2753,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),(R Z6838 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1851 68),Z7647,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3013 57),(R (R (R Z4460 u32 32) u96 96) u124 124)⟩,⟨⟨Z882,Z7016,Z882,Z882⟩,Z2045,Z3531,(R Z4702 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5432 u32 32) u91 91) u96 96),Z35,Z35⟩,⟨Z1192,Z7228,Z1192,Z1192⟩,(R u111 Z2490 111),Z3877⟩,⟨⟨(R Z333 u79 79),Z5828,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z7448,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u53 Z2809 53),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z6890 u74 74),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 Z1914 117),(R Z7701 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3182 u64 64),Z4500⟩,⟨⟨(R u4 Z976 4),(R (R Z7052 u64 64) u74 74),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2189,Z3633,(R (R (R Z4980 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1290,(R (R Z7289 u64 64) u110 110),Z1290,Z1290⟩,(R (R Z2661 u113 113) u123 123),(R Z4068 u79 79)⟩,⟨⟨(R u68 Z372 68),(R Z6739 u74 74),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u1 Z1663 1),Z7490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2847 117),(R Z4324 u91 91)⟩,⟨⟨(R u14 Z668 14),Z6923,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1969,(R Z7759 u110 110),Z1969,Z1969⟩,(R (R Z3314 u96 96) u126 126),Z4604⟩,⟨⟨(R u53 Z1032 53),(R Z7076 u74 74),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u106 Z2270 106),Z3722,(R (R Z5034 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5631 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1396,Z7344,Z1396,Z1396⟩,(R u53 Z2724 53),(R Z4130 u91 91)⟩,⟨⟨Z515,Z6782,Z515,Z515⟩,⟨Z1814,Z7580,Z1814,Z1814⟩,Z2909,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z758,(R Z6967 u110 110),Z758,Z758⟩,(R u111 Z2011 111),Z3412,Z4658⟩,⟨⟨Z1116,(R (R Z7136 u64 64) u74 74),Z1116,Z1116⟩,Z2362,Z3763,(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z7190,Z1160,Z1160⟩,Z2465,Z3854⟩,⟨⟨(R Z280 u78 78),(R Z5661 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1500,Z7429,Z1500,Z1500⟩,(R u53 Z2758 53),Z4224⟩,⟨⟨(R u68 Z589 68),(R Z6855 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1859 68),(R Z7656 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z3073 u58 58) u64 64),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z7026 u64 64),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2058,Z3546,Z4720⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1215,Z7239,Z1215,Z1215⟩,Z2576,Z3881⟩,⟨⟨(R u4 Z340 4),(R Z6517 u110 110),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1566,(R Z7457 u110 110),Z1566,Z1566⟩,(R u53 Z2819 53),(R Z4282 u90 90)⟩,⟨⟨(R u14 Z656 14),Z6901,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1925,(R Z7722 u64 64),Z1925,Z1925⟩,(R Z3233 u64 64),(R Z4508 u126 126)⟩,⟨⟨(R u4 Z984 4),(R Z7058 u74 74),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2212 u47 47),Z3647,(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1305,Z7297,Z1305,Z1305⟩,Z2666,(R Z4080 u79 79)⟩,⟨⟨(R u68 Z379 68),(R (R Z6744 u74 74) u110 110),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1712,Z7516,Z1712,Z1712⟩,(R Z2880 u64 64),(R Z4338 u91 91)⟩,⟨⟨(R u14 Z672 14),(R Z6931 u64 64),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1974 u110 110),(R Z7768 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3337,(R Z4626 u114 114)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7081 u64 64) u74 74),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2295,Z3729,(R Z5047 u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R Z7361 u64 64),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,(R u53 Z2729 53),Z4142⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6787,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1818,(R Z7601 u110 110),Z1818,Z1818⟩,(R u57 Z2921 57),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z6978 u110 110),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u111 Z2020 111),Z3422,(R Z4674 u114 114)⟩,⟨⟨Z1123,(R (R Z7154 u74 74) u110 110),Z1123,Z1123⟩,(R u111 Z2428 111),Z3780,(R (R (R Z5244 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1176,Z7195,Z1176,Z1176⟩,(R (R Z2475 u47 47) u64 64),Z3861⟩,⟨⟨Z302,Z5728,Z302,Z302⟩,⟨Z1509,Z7435,Z1509,Z1509⟩,(R u53 Z2762 53),(R Z4232 u114 114)⟩,⟨⟨(R u14 Z602 14),(R Z6874 u110 110),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u68 Z1864 68),(R Z7674 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 (R u53 Z3110 53) 57),Z4472⟩,⟨⟨Z940,(R (R Z7033 u64 64) u110 110),Z940,Z940⟩,Z2078,Z3577,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1229 u96 96),(R Z7261 u110 110),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2613,Z3885⟩,⟨⟨(R u4 Z347 4),(R Z6727 u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1570,(R Z7473 u64 64),Z1570,Z1570⟩,(R u117 Z2833 117),(R Z4298 u90 90)⟩,⟨⟨(R u14 Z660 14),Z6908,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1942,(R (R Z7729 u64 64) u110 110),Z1942,Z1942⟩,(R u111 Z3245 111),(R Z4532 u114 114)⟩,⟨⟨(R u68 Z999 68),(R Z7063 u74 74),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 Z2233 111),Z3684,(R (R (R (R Z4989 u32 32) u79 79) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5621 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1347,Z7302,Z1347,Z1347⟩,Z2677,(R (R Z4100 u79 79) u114 114)⟩,⟨⟨(R u65 Z424 65),Z6758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,(R Z7530 u64 64),Z1765,Z1765⟩,Z2895,(R Z4354 u91 91)⟩,⟨⟨Z710,Z6937,Z710,Z710⟩,⟨Z1984,(R Z7828 u110 110),Z1984,Z1984⟩,Z3353,Z4634⟩,⟨⟨Z1076,(R (R Z7117 u64 64) u74 74),Z1076,Z1076⟩,(R Z2321 u47 47),Z3737,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z7382 u64 64),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,(R u53 Z2736 53),Z4158⟩,⟨⟨(R u4 Z551 4),(R Z6792 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1828 4),(R Z7628 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R u57 Z2929 57) u58 58),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z6988 u110 110),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2031,Z3465,(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z1128,(R (R Z7166 u64 64) u74 74),Z1128,Z1128⟩,(R u111 Z2433 111),Z3791,Z5251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5267,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1134,Z7176,Z1134,Z1134⟩,(R u111 Z2444 111),Z3826⟩,⟨⟨Z228,(R (R (R Z5647 u32 32) u96 96) u124 124),Z228,Z228⟩,⟨Z1476,(R (R Z7394 u64 64) u110 110),Z1476,Z1476⟩,(R u117 Z2745 117),(R Z4182 u126 126)⟩,⟨⟨(R u4 Z561 4),(R Z6825 u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1837 4),Z7644,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3010 57),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7008 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2039,Z3503,Z4694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R Z7223 u110 110),Z1181,Z1181⟩,(R u111 Z2487 111),Z3874⟩,⟨⟨(R Z329 u79 79),Z5792,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u14 Z1520 14),(R Z7443 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2806,(R Z4248 u126 126)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z6884 u74 74),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u117 Z1905 117),(R Z7687 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3179 u58 58) u64 64),(R Z4492 u114 114)⟩,⟨⟨(R Z969 u91 91),(R Z7044 u74 74),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u57 Z2095 57),Z3613,(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5589 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7282 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2649,(R (R Z4062 u79 79) u91 91)⟩,⟨⟨(R u68 Z366 68),(R Z6736 u74 74),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z7484 u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u117 Z2844 117),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u14 Z665 14),Z6917,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1957,Z7754,Z1957,Z1957⟩,(R (R Z3311 u124 124) u126 126),Z4552⟩,⟨⟨(R u68 Z1012 68),(R Z7072 u74 74),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2266 u42 42),Z3716,(R Z5025 u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5628 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1364,Z7333,Z1364,Z1364⟩,(R Z2717 u124 124),(R Z4120 u79 79)⟩,⟨⟨Z493,(R Z6775 u110 110),Z493,Z493⟩,⟨Z1790,Z7568,Z1790,Z1790⟩,Z2906,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z719,(R Z6958 u64 64),Z719,Z719⟩,⟨(R u111 Z2005 111),(R Z7842 u64 64),(R u111 Z2005 111),(R u111 Z2005 111)⟩,Z3382,(R Z4652 u114 114)⟩,⟨⟨Z1110,(R Z7128 u74 74),Z1110,Z1110⟩,Z2356,Z3758,(R Z5214 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,Z7182,Z1155,Z1155⟩,(R u111 (R Z2452 u79 79) 111),Z3833⟩,⟨⟨Z270,(R (R (R Z5651 u32 32) u96 96) u124 124),Z270,Z270⟩,⟨(R (R Z1496 u89 89) u125 125),Z7424,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2754 53),Z4206⟩,⟨⟨(R u68 Z577 68),(R Z6844 u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u68 Z1853 68),(R Z7648 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3014 57),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z885,(R Z7018 u110 110),Z885,Z885⟩,Z2050,Z3534,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1203 u32 32),Z7229,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2506 u110 110),Z3878⟩,⟨⟨Z334,(R Z5864 u126 126),Z334,Z334⟩,⟨Z1553,(R Z7449 u110 110),Z1553,Z1553⟩,(R u53 Z2810 53),(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R u14 Z653 14),(R Z6892 u74 74),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u117 Z1917 117),(R Z7704 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z3183 u58 58),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z7053 u74 74),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2193,Z3641,(R (R (R Z4982 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5596 u32 32) u96 96) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1299,Z7293,Z1299,Z1299⟩,(R Z2662 u113 113),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z373 68),(R Z6741 u74 74),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1689 65),Z7502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2848 117),(R Z4326 u91 91)⟩,⟨⟨(R u14 Z669 14),Z6925,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1971 u110 110),(R Z7762 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3315 u96 96) u124 124),Z4606⟩,⟨⟨(R u53 Z1038 53),(R Z7077 u74 74),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2279 106),Z3725,(R Z5038 u79 79)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5632 u32 32) u96 96) u114 114),Z175,Z175⟩,⟨Z1398,(R Z7349 u110 110),Z1398,Z1398⟩,(R u53 Z2725 53),Z4134⟩,⟨⟨Z517,Z6783,Z517,Z517⟩,⟨Z1815,Z7586,Z1815,Z1815⟩,Z2910,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u14 Z759 14),(R Z6970 u64 64),(R u14 Z759 14),(R u14 Z759 14)⟩,(R u111 Z2012 111),Z3413,Z4660⟩,⟨⟨Z1118,(R (R Z7141 u74 74) u110 110),Z1118,Z1118⟩,(R u14 Z2363 14),Z3775,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,Z7191,Z1163,Z1163⟩,Z2467,Z3858⟩,⟨⟨Z281,(R Z5685 u126 126),Z281,Z281⟩,⟨(R u14 Z1506 14),(R Z7430 u110 110),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u53 Z2759 53),Z4226⟩,⟨⟨(R u68 Z590 68),(R Z6865 u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1860 68),(R Z7659 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3074 u58 58) u64 64),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z924,(R Z7027 u110 110),Z924,Z924⟩,Z2059,Z3550,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1218,(R Z7247 u64 64),Z1218,Z1218⟩,(R Z2581 u58 58),Z3882⟩,⟨⟨(R u4 Z341 4),(R Z6713 u74 74),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1567,(R Z7460 u64 64),Z1567,Z1567⟩,(R u53 Z2820 53),(R Z4286 u90 90)⟩,⟨⟨(R u14 Z657 14),Z6902,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1937,(R Z7723 u110 110),Z1937,Z1937⟩,(R (R Z3234 u47 47) u64 64),Z4522⟩,⟨⟨(R u4 Z986 4),(R Z7059 u74 74),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2215 u47 47),Z3651,(R (R (R Z4986 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1310 u58 58),Z7298,(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2667,(R Z4088 u79 79)⟩,⟨⟨Z387,(R Z6746 u74 74),Z387,Z387⟩,⟨(R Z1734 u42 42),(R Z7518 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2881 u64 64),(R Z4344 u91 91)⟩,⟨⟨Z706,Z6934,Z706,Z706⟩,⟨(R Z1975 u110 110),(R (R Z7793 u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3341,(R Z4628 u114 114)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7094 u64 64) u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2316 u47 47),Z3732,(R (R Z5052 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5636 u32 32) u96 96) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R Z7366 u110 110),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,(R u53 Z2731 53),Z4144⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6788,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1822 4),(R Z7604 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2922 57),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z6981 u64 64),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u111 Z2021 111),Z3425,(R Z4676 u114 114)⟩,⟨⟨Z1124,(R (R Z7159 u74 74) u110 110),Z1124,Z1124⟩,(R u111 Z2429 111),Z3784,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,Z7196,Z1177,Z1177⟩,(R (R Z2478 u47 47) u64 64),Z3862⟩,⟨⟨Z303,(R Z5730 u126 126),Z303,Z303⟩,⟨(R u14 Z1510 14),Z7437,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u53 Z2763 53),Z4238⟩,⟨⟨(R u14 Z603 14),(R Z6877 u64 64),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u53 Z1874 53),(R Z7677 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 (R u53 Z3116 53) 57),Z4478⟩,⟨⟨Z943,(R Z7036 u64 64),Z943,Z943⟩,Z2079,Z3586,(R (R (R Z4908 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5487 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1231,(R Z7264 u64 64),Z1231,Z1231⟩,Z2623,Z3886⟩,⟨⟨(R u4 Z352 4),(R Z6730 u64 64),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1571,(R Z7475 u110 110),Z1571,Z1571⟩,(R u117 Z2834 117),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u14 Z661 14),Z6910,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1945,(R Z7732 u64 64),Z1945,Z1945⟩,(R u111 Z3247 111),Z4538⟩,⟨⟨(R u68 Z1002 68),(R (R Z7064 u74 74) u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2239 u105 105) u123 123),Z3686,(R (R (R Z4990 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,(R Z7303 u110 110),Z1349,Z1349⟩,(R (R Z2713 u114 114) u124 124),(R Z4104 u79 79)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R Z6760 u110 110),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z1782,Z7540,Z1782,Z1782⟩,Z2896,(R Z4356 u91 91)⟩,⟨⟨Z711,Z6939,Z711,Z711⟩,⟨(R Z1998 u47 47),(R Z7832 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3355,Z4636⟩,⟨⟨Z1098,(R Z7118 u74 74),Z1098,Z1098⟩,(R u111 Z2336 111),Z3738,(R (R (R Z5125 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1447,(R Z7384 u110 110),Z1447,Z1447⟩,(R u117 Z2737 117),Z4162⟩,⟨⟨(R u4 Z554 4),Z6795,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1831 4),Z7633,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3000 57),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z6991 u64 64),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2032,Z3467,(R (R Z4684 u114 114) u124 124)⟩,⟨⟨Z1129,(R (R Z7168 u74 74) u110 110),Z1129,Z1129⟩,(R u111 Z2435 111),Z3801,Z5259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5288,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1135,Z7177,Z1135,Z1135⟩,(R u111 (R Z2449 u79 79) 111),Z3827⟩,⟨⟨(R u14 Z243 14),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1481,(R Z7397 u64 64),Z1481,Z1481⟩,(R u117 Z2751 117),(R Z4190 u90 90)⟩,⟨⟨(R u4 Z563 4),(R Z6828 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1838 4),Z7645,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3011 57),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨Z864,Z7010,Z864,Z864⟩,Z2042,Z3505,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5365 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R Z7226 u64 64),Z1186,Z1186⟩,(R u111 Z2488 111),Z3875⟩,⟨⟨Z330,(R Z5812 u126 126),Z330,Z330⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z7444,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u53 Z2807 53),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z6885 u74 74),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1907 117),(R Z7693 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R Z3180 u58 58) u64 64),Z4496⟩,⟨⟨Z970,(R Z7048 u74 74),Z970,Z970⟩,(R u122 (R u106 Z2176 106) 122),Z3620,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5590 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1245 57),(R Z7283 u110 110),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2658,(R (R Z4064 u79 79) u91 91)⟩,⟨⟨(R u68 Z367 68),(R Z6737 u74 74),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z7485 u64 64) u110 110),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u117 Z2845 117),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R u14 Z666 14),Z6920,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1963,(R Z7755 u110 110),Z1963,Z1963⟩,(R (R (R Z3312 u96 96) u124 124) u126 126),Z4590⟩,⟨⟨(R u68 Z1016 68),(R Z7073 u74 74),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2268 u42 42),Z3719,(R Z5029 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1365,(R Z7339 u110 110),Z1365,Z1365⟩,(R (R Z2718 u114 114) u124 124),Z4122⟩,⟨⟨Z512,(R Z6778 u64 64),Z512,Z512⟩,⟨Z1808,(R Z7574 u110 110),Z1808,Z1808⟩,Z2907,Z4406⟩,⟨⟨Z722,Z6961,Z722,Z722⟩,⟨Z2007,(R (R Z7845 u64 64) u110 110),Z2007,Z2007⟩,Z3385,Z4654⟩,⟨⟨Z1113,(R (R Z7133 u74 74) u110 110),Z1113,Z1113⟩,(R u14 Z2357 14),Z3759,(R (R Z5220 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1156,(R Z7184 u110 110),Z1156,Z1156⟩,(R u111 (R Z2453 u79 79) 111),Z3837⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5652 u32 32) u96 96) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7425,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2755 53),Z4210⟩,⟨⟨(R u68 Z580 68),(R Z6847 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1854 68),Z7650,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3015 57),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨Z887,(R Z7021 u64 64),Z887,Z887⟩,Z2052,Z3540,(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1208 u32 32),(R Z7237 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3879⟩,⟨⟨(R u4 Z335 4),Z6077,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1564,Z7451,Z1564,Z1564⟩,(R u53 Z2817 53),(R Z4266 u90 90)⟩,⟨⟨(R u14 Z654 14),(R (R Z6897 u74 74) u110 110),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1919,(R Z7717 u64 64),Z1919,Z1919⟩,Z3211,(R Z4504 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z7056 u74 74),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2198,Z3642,(R (R (R Z4983 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5597 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1300,Z7295,Z1300,Z1300⟩,(R (R Z2663 u113 113) u123 123),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z377 68),(R Z6742 u74 74),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1698 65),(R Z7508 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2859,(R Z4328 u91 91)⟩,⟨⟨(R u14 Z670 14),Z6926,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1972 u110 110),(R Z7764 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z3316 u96 96) u124 124) u126 126),Z4608⟩,⟨⟨(R u117 Z1053 117),(R (R Z7078 u74 74) u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2281 106),Z3726,(R (R Z5040 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5633 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1403,(R Z7352 u64 64),Z1403,Z1403⟩,(R u53 Z2726 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6784,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1816,(R Z7587 u64 64),Z1816,Z1816⟩,Z2911,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u14 Z760 14),Z6972,(R u14 Z760 14),(R u14 Z760 14)⟩,(R u111 Z2014 111),Z3417,(R Z4666 u126 126)⟩,⟨⟨Z1119,(R (R Z7144 u64 64) u74 74),Z1119,Z1119⟩,(R u14 Z2364 14),Z3776,(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,Z7192,Z1164,Z1164⟩,Z2469,Z3859⟩,⟨⟨Z290,(R Z5691 u126 126),Z290,Z290⟩,⟨Z1507,(R Z7433 u64 64),Z1507,Z1507⟩,(R u53 Z2760 53),Z4228⟩,⟨⟨(R u68 Z592 68),(R Z6870 u110 110),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1862 68),(R Z7672 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R Z3075 u58 58) u64 64),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z935,(R Z7030 u64 64),Z935,Z935⟩,Z2070,Z3566,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1221,(R Z7253 u110 110),Z1221,Z1221⟩,(R Z2582 u58 58),Z3883⟩,⟨⟨(R u4 Z345 4),Z6716,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1568,Z7462,Z1568,Z1568⟩,(R u53 Z2821 53),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u14 Z658 14),Z6905,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1939,(R Z7726 u64 64),Z1939,Z1939⟩,(R (R Z3235 u47 47) u64 64),Z4526⟩,⟨⟨(R u4 Z987 4),(R Z7061 u74 74),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u111 Z2220 111),Z3675,(R (R (R Z4987 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5607 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1311 u58 58),Z7300,(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2668,(R Z4092 u79 79)⟩,⟨⟨(R u1 Z389 1),(R (R Z6747 u64 64) u74 74),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1738 u42 42),(R Z7521 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R Z2883 u64 64),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨Z707,Z6935,Z707,Z707⟩,⟨(R Z1976 u110 110),(R Z7817 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3351,Z4630⟩,⟨⟨(R u117 Z1067 117),(R Z7108 u74 74),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2318 u47 47),Z3733,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5637 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R Z7369 u64 64),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,(R u53 Z2732 53),Z4146⟩,⟨⟨Z546,(R Z6789 u110 110),Z546,Z546⟩,⟨(R u4 Z1825 4),(R Z7619 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2927 57),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z6982,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,(R u111 Z2023 111),Z3427,(R Z4678 u114 114)⟩,⟨⟨Z1125,(R (R Z7162 u64 64) u74 74),Z1125,Z1125⟩,(R u111 Z2430 111),Z3786,(R (R Z5246 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z7197,Z1178,Z1178⟩,(R (R Z2479 u47 47) u64 64),Z3866⟩,⟨⟨Z304,Z5731,Z304,Z304⟩,⟨(R u14 Z1517 14),Z7438,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u117 Z2782 117),Z4240⟩,⟨⟨(R u14 Z609 14),(R Z6879 u110 110),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u53 Z1879 53),(R Z7678 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 (R u53 Z3122 53) 57),Z4482⟩,⟨⟨(R Z964 u91 91),(R Z7037 u74 74),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2080,Z3589,(R (R (R Z4924 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5508 u91 91) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1233 u96 96),Z7266,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2634,(R Z3914 u91 91)⟩,⟨⟨(R u4 Z353 4),(R Z6732 u74 74),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1572,(R Z7478 u64 64),Z1572,Z1572⟩,(R u117 Z2835 117),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R u14 Z662 14),Z6911,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1948,(R Z7737 u110 110),Z1948,Z1948⟩,(R u111 Z3257 111),(R Z4542 u124 124)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7067 u64 64) u74 74),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2242,Z3691,(R Z4994 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5624 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1353,(R Z7306 u64 64),Z1353,Z1353⟩,(R (R Z2714 u114 114) u124 124),(R Z4108 u79 79)⟩,⟨⟨(R u14 Z446 14),Z6764,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1787,(R Z7562 u110 110),Z1787,Z1787⟩,Z2900,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z713,Z6940,Z713,Z713⟩,⟨Z2000,(R Z7836 u64 64),Z2000,Z2000⟩,Z3357,(R Z4638 u124 124)⟩,⟨⟨Z1101,(R Z7123 u74 74),Z1101,Z1101⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3739,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1469,(R Z7387 u64 64),Z1469,Z1469⟩,(R u117 Z2740 117),(R Z4166 u114 114)⟩,⟨⟨(R u4 Z555 4),Z6796,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1833 4),(R Z7639 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z3001 57),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z6997 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2033,Z3493,(R (R Z4686 u114 114) u126 126)⟩,⟨⟨Z1130,(R (R (R Z7169 u64 64) u74 74) u110 110),Z1130,Z1130⟩,(R u111 Z2438 111),Z3803,Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15727 ok15727)
