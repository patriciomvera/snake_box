import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23949 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 119858847760436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 15235022880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 127555966140476) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 117656804573189) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 14630469710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 16845946950) (lf 16174948553) (lf 16174948553)) (lf 132507191877809)) (node (node (lf 12147957909) (lf 15301640197) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 1144034160575987790) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043033) (lf 891790797719519246) (lf 136903762043033) (lf 136903762043033)) (lf 17114783959)) (node (node (lf 4228128791) (lf 1144052852877934716) (lf 4228128791) (lf 4228128791)) (node (lf 94905178115550791936065562) (lf 1022405085873045518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 127553684439066) (lf 1859747) (lf 1859747)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 8855401024664405458996) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1130507971215212582) (lf 7047028805) (lf 7047028805)) (lf 1958091)) (node (node (lf 1417357) (lf 12080685108) (lf 1417357) (lf 1417357)) (node (lf 62125695688749) (lf 17046683732) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 16846225512) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023669)) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 1026943867054456916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 7969732111551181389844) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 136905641238745)) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 1423171021246464044) (lf 1022405086275698708) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892455) (lf 91270471270436) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 963870381587415094) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 11811971120) (lf 6107521091) (lf 6107521091)) (lf 16980517101)) (node (node (lf 5436088337) (lf 100064484294710) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973401623) (lf 5682263785514463297550) (lf 5973401623) (lf 5973401623)) (lf 2007157)) (node (node (lf 1269787) (lf 125353251864660) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 9298140915524447191126) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107619407) (lf 7305604289999667413014) (lf 6107619407) (lf 6107619407)) (lf 2056411)) (node (node (lf 88255274378863047984037892) (lf 810743596075876398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 1022413882503069718) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 7231952430489609371686) (lf 62129454243941) (lf 62129454243941)) (lf 3424565))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 138550948364346) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756332327052) (lf 124807186972732) (lf 129756332327052) (lf 129756332327052)) (lf 7449927727)) (node (node (lf 5570207763) (lf 1089614) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 7231844330904412749838) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547829)) (node (node (lf 12684845197) (lf 1026940570734198874) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297257) (lf 1022395190134030348) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510223393) (lf 107762206408726) (lf 6510223393) (lf 6510223393)) (lf 140204511772910)) (node (node (lf 1368103) (lf 1080959575597367342) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1022435873004388378) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 127555160834096) (lf 132506789404841) (lf 132506789404841)) (lf 3309885)))) (node (node (node (node (lf 286739) (lf 3293529) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 131953475846196) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 1022418281489170468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909355) (lf 127556100358206) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 819750798753185838) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 16107044942) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 15235416144) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587504)) (node (node (lf 5838921751) (lf 15436144742) (lf 5838921751) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 1135030259721961550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 118756785979406) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16577650871)) (node (node (lf 516129) (lf 810742496161595436) (lf 516129) (lf 516129)) (node (lf 105015911276699) (lf 1022420479036063758) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 828750298540867616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195157))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 9298239976024551850036) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 124805710577702) (lf 13490512069) (lf 13490512069)) (lf 2056395)) (node (node (lf 79174434898054) (lf 98964972666932) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995625029) (lf 81373255860236) (lf 51132995625029) (lf 51132995625029)) (lf 2007219)) (node (node (lf 5972959257) (lf 123154362794062) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 1080989262411497556) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725987057749) (lf 96766955749396) (lf 68725987057749) (lf 68725987057749)) (lf 1121531563521933528)) (node (node (lf 123156108083344) (lf 1116987273641574444) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091067) (lf 1022418280415428628) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 101166076067876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 9371972910223507357750) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 1022420481854636088) (lf 14698504387) (lf 14698504387)) (lf 1941733)) (node (node (lf 11879456911) (lf 1008906381149601846) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 6789077437138304417806) (lf 119311441748167) (lf 119311441748167)) (lf 8121131061)) (node (node (lf 14698111123) (lf 131950321729620) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 9298239994716249522262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745551) (lf 7231844335302459260950) (lf 745551) (lf 745551)) (lf 14020088513050675347548)) (node (node (lf 99517413499043) (lf 102266258800686) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 1130512368188047382) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 7231979452087373643814) (lf 62129454243913) (lf 62129454243913)) (lf 3473719))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1116994970222968890) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 16845865020) (lf 44535523106831) (lf 44535523106831)) (lf 16175194343)) (node (node (lf 14161191059) (lf 1089620) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 90169483231246) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447)) (node (node (lf 12684796045) (lf 1026943867054456839) (lf 12684796045) (lf 12684796045)) (node (lf 833265998702641304) (lf 1022408384273760268) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622460577) (lf 127553416003606) (lf 123709622460577) (lf 123709622460577)) (lf 1148555360443678910)) (node (node (lf 88859811084653856798556166) (lf 8855401021365870575662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 1022407286104293408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 7674737348549831868472) (lf 132506789388457) (lf 132506789388457)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 98961684283444) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 1022431475628900388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133264657432618) (lf 114362497499206) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 95666572001326) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 14362001492) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 1044959922616074328) (lf 5839167571) (lf 5839167571)) (lf 1085497268139327664)) (node (node (lf 963853893275631750) (lf 16643981317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 1135039055815114830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454455960) (lf 5903633724897170210836) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 13872496543863466164312)) (node (node (lf 4228079631) (lf 11543363628) (lf 4228079631) (lf 4228079631)) (node (lf 9224227824150619963546) (lf 972855591482097678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 104464342564896) (lf 134705812644005) (lf 134705812644005)) (lf 3326229))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1022418282294476848) (lf 14027399365) (lf 14027399365)) (lf 1941613)) (node (node (lf 1140973581) (lf 1026919677798285319) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 139652339056726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 96766418878476) (lf 48933972254741) (lf 48933972254741)) (lf 2023603)) (node (node (lf 12416393367) (lf 131950455947342) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 1117019159478976596) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523620443) (lf 104463537258516) (lf 8523620443) (lf 8523620443)) (lf 1121530463204868280)) (node (node (lf 11208532131) (lf 8855401020266358947884) (lf 11208532131) (lf 11208532131)) (node (lf 16980091053) (lf 124804502618132) (lf 16980091053) (lf 16980091053)) (node (lf 128108608413863) (lf 108862657576996) (lf 128108608413863) (lf 128108608413863)) (lf 3522861))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 12482936890) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906513093) (lf 124806918537272) (lf 15906513093) (lf 15906513093)) (lf 1941677)) (node (node (lf 14026940557) (lf 1080963975053443126) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 82472901722126) (lf 135804250415255) (lf 135804250415255)) (lf 7852564565)) (node (node (lf 120409073868947) (lf 1008923973335646294) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 9298167939321234718810) (lf 66524279136281) (lf 66524279136281)) (node (lf 1040471) (lf 87970996813846) (lf 1040471) (lf 1040471)) (lf 139104664527037)) (node (node (lf 125905692598437) (lf 119858445107246) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833775) (lf 1044959918186889238) (lf 140200551833775) (lf 140200551833775)) (node (lf 66528037642313) (lf 101166881374256) (lf 66528037642313) (lf 66528037642313)) (lf 3309881))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 124807723843652) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447603) (lf 981902372551442510) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426865689) (lf 96766553096206) (lf 66526426865689) (lf 66526426865689)) (lf 7986798679)) (node (node (lf 103364831690892) (lf 1080987063388209159) (lf 103364831690892) (lf 103364831690892)) (node (lf 1116994424628641944) (lf 1022425976460066828) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709555343520) (lf 91269800181786) (lf 123709555343520) (lf 123709555343520)) (lf 3178761)) (node (node (lf 100617059360931) (lf 9298167915131978907694) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115941660810297348) (lf 1022420480244023328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 12348784696) (lf 136905372803241) (lf 136905372803241)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3342685) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1026919677798547508) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 15235055652) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 13959397456) (lf 1941707) (lf 1941707))) (node (node (lf 1155211) (lf 1008901983103090734) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651726) (lf 15435874388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 811100) (lf 14430134467) (lf 14430134467)) (lf 974931)) (node (node (lf 1253401) (lf 16912449541) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 1135024762163740756) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584816600607743361050) (lf 84672327663636) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 13872496543862660726840)) (node (node (lf 188431) (lf 123156845821996) (lf 188431) (lf 188431)) (node (lf 33539064504365) (lf 15234875406) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 10738171936) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 126456051843126) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1022431476434206768) (lf 15638077641) (lf 15638077641)) (lf 8389501029)) (node (node (lf 2214731789) (lf 12214902838) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974708232082422267924) (lf 108861046964236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1859795)) (node (node (lf 14563877013) (lf 117656670355540) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 1135043453861691476) (lf 105015642841239) (lf 105015642841239)) (node (lf 794711) (lf 9932865556) (lf 794711) (lf 794711)) (lf 1007707)) (node (node (lf 8338730055520019054755) (lf 8855464070661142249516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 1022405086409916438) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394278) (lf 1044925280483508260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457327))) (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362766885004) (lf 16845832248) (lf 114362766885004) (lf 114362766885004)) (lf 7584211023)) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 84671925010446) (lf 972895731106496662) (lf 972895731106496662)) (lf 16712114405)) (node (node (lf 10805797005) (lf 1117010364392734806) (lf 10805797005) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 8486529217773582450784) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321745) (lf 7969822184643240591382) (lf 6510321745) (lf 6510321745)) (lf 139105000063164)) (node (node (lf 8412490009117514285188) (lf 136351119769646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796044462) (lf 1022413882771505178) (lf 139650796044462) (lf 139650796044462)) (node (lf 136904835916005) (lf 108863462883376) (lf 136904835916005) (lf 136904835916005)) (lf 3473723))) (node (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 9298239979323086733370) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 1022435875957178438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13577312605488510992464)) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995733) (lf 1144031961552699470) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297449857048) (lf 7010609502809062080526) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16712130791)) (node (node (lf 2214813711) (lf 1117018059967332359) (lf 2214813711) (lf 2214813711)) (node (lf 33539064487963) (lf 1022398488803180558) (lf 33539064487963) (lf 33539064487963)) (node (lf 843875) (lf 104463939911706) (lf 843875) (lf 843875)) (lf 3293449)) (node (node (lf 6715398561535624495238) (lf 8855274923874838855732) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 1022431475360464928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 108864268189756) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375445))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 16845635616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 114361960628286) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 11543814188) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 15033172046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16175079633) (lf 1022435876628267088) (lf 16175079633) (lf 16175079633)) (lf 132507057660081)) (node (node (lf 810731505810817156) (lf 15301910628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 1026943867054456910) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930377) (lf 108861181181966) (lf 136904298930377) (lf 136904298930377)) (lf 17114783927)) (node (node (lf 270359) (lf 95669054717996) (lf 270359) (lf 270359)) (node (lf 94905178124557991190806554) (lf 1022407284896333838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 7231871362397781671968) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 9150611980239078457396) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (lf 1958059)) (node (node (lf 5301985295) (lf 12080021511) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076883) (lf 5903597691702104670220) (lf 51133264076883) (lf 51133264076883)) (lf 2056437)) (node (node (lf 3825410069) (lf 9060384846) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1035951066443415636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 90169885884436) (lf 53332555817045) (lf 53332555817045)) (lf 136905641238713)) (node (node (lf 1297089471455625232) (lf 139649520484396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399665325) (lf 1022407285298987028) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 8560081973902582349860) (lf 57731273252903) (lf 57731273252903)) (lf 3227941))) (node (node (node (lf 1171591) (lf 3441009) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 1080963973643927606) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 15235153968) (lf 1663171) (lf 1663171)) (lf 1974509)) (node (node (lf 5436219409) (lf 100064618512438) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026295952) (lf 126458870415456) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 81373390077966) (lf 48934106488855) (lf 48934106488855)) (lf 8389599349)) (node (node (lf 3959644179) (lf 125351037140999) (lf 3959644179) (lf 3959644179)) (node (lf 9076653869361651925158) (lf 9371927891819419615318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523571287) (lf 693636812161368086) (lf 8523571287) (lf 8523571287)) (lf 2056379)) (node (node (lf 88255274414891845003001860) (lf 8043591159733843034158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 1130500273559961622) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 8560118003799113007142) (lf 66527500755045) (lf 66527500755045)) (lf 3473717))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 139650460008506) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 1044959920737026108) (lf 44535523139655) (lf 44535523139655)) (lf 8523735119)) (node (node (lf 10134659219) (lf 638983) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 139654083887216) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 720654011879129102) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 10805747853) (lf 1026940570868416602) (lf 10805747853) (lf 10805747853)) (node (lf 136901614297241) (lf 1022399588180606988) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555800609) (lf 108861718052886) (lf 53332555800609) (lf 53332555800609)) (lf 1148555360443678910)) (node (node (lf 56628003282983) (lf 981880382318870574) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161584323) (lf 124804905271322) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915945) (lf 8560136028093227171896) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 136351522422836) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 1022420480512458788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811083) (lf 108864805060676) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 11678031918) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 16643981390) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353681) (lf 16846028880) (lf 132506252353681) (lf 132506252353681)) (lf 8892402629997261095088)) (node (node (lf 84023517546404981246148614) (lf 16107044869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 1144037459110920270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454570648) (lf 9530212366) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2039929)) (node (node (lf 1812127759) (lf 100067101294636) (lf 1812127759) (lf 1812127759)) (node (lf 105015911211163) (lf 1022425976594284558) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 101165807632416) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227925))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 102266795671606) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 1044959919260631078) (lf 14027399367) (lf 14027399367)) (lf 2056363)) (node (node (lf 95667176464518) (lf 98961684070407) (lf 95667176464518) (lf 95667176464518)) (node (lf 11215841098488869093392) (lf 131955757547606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 82472767504396) (lf 46734814781461) (lf 46734814781461)) (lf 2056439)) (node (node (lf 5973155865) (lf 125353386082382) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 1117018059967332436) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567305453124927572) (lf 828743701471100948) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 1121531563521933496)) (node (node (lf 1335331) (lf 981879282807242796) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 1022420479438716948) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 7969840206738331500580) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863))) (node (node (node (lf 204807) (lf 3391859) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 9298194941127789690934) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 882806688678707256) (lf 14698504331) (lf 14698504331)) (lf 15906676909)) (node (node (lf 14026940559) (lf 1026920779524898870) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7231799294908138962958) (lf 119311441748119) (lf 119311441748119)) (lf 8389566565)) (node (node (lf 12550627467) (lf 136347495596039) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 9372081014206750490710) (lf 1515577) (lf 1515577)) (node (lf 1040475) (lf 7305631311597431685142) (lf 1040475) (lf 1040475)) (lf 14020088513050675347516)) (node (node (lf 125905692565667) (lf 11677581358) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911309487) (lf 1022431474689376278) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642341) (lf 108862791794726) (lf 66528037642341) (lf 66528037642341)) (lf 3211577))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1080966172667183162) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465167) (lf 12751495230) (lf 5436465167) (lf 5436465167)) (lf 17114734831)) (node (node (lf 10403111059) (lf 1106004) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 131948912214094) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 6494001589552452780046) (lf 66526963769429) (lf 66526963769429)) (lf 8523800679)) (node (node (lf 846764701211852940) (lf 1035951066443415559) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1116994424628740264) (lf 1022413881831981068) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101264080) (lf 7231844337501482516506) (lf 15101264080) (lf 15101264080)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 8265123225404600696878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1022408385615937568) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 7969885253729721565240) (lf 136904835899593) (lf 136904835899593)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1035926877187457076) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1022435873675477028) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 13288308806) (lf 1958125) (lf 1958125))) (node (node (lf 1206973497100812292) (lf 963865986829303854) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7010555477762724118670) (lf 14630469716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 15235481688) (lf 6107603027) (lf 6107603027)) (lf 974965)) (node (node (lf 7896026202252887867526) (lf 16644087928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 1144052852273938510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 6789077440436839301140) (lf 1794139) (lf 1794139)) (lf 13872496543863466164280)) (node (node (lf 221199) (lf 11543412780) (lf 221199) (lf 221199)) (node (lf 9224218816401005428890) (lf 1022435872199081998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 108862389141536) (lf 128108474179749) (lf 128108474179749)) (lf 3162391))) (node (node (node (lf 1220741) (lf 3260777) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 119858981978166) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 1022424879364341808) (lf 14564270277) (lf 14564270277)) (lf 7584194661)) (node (node (lf 2214731791) (lf 1080962875541815348) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995510293) (lf 101164465455116) (lf 51132995510293) (lf 51132995510293)) (lf 2056419)) (node (node (lf 14563877015) (lf 136347495546887) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 1117024657037197396) (lf 101717107859607) (lf 101717107859607)) (node (lf 794715) (lf 107762072190996) (lf 794715) (lf 794715)) (lf 2056315)) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 1044959918052671508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 114360215797796) (lf 131407143297191) (lf 131407143297191)) (lf 3359023))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 117660227125306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027366541) (lf 101163324899384) (lf 14027366541) (lf 14027366541)) (lf 1957999)) (node (node (lf 11879587985) (lf 1135007170716205110) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 5903651735997144842254) (lf 118211661586583) (lf 118211661586583)) (lf 7852564533)) (node (node (lf 120409073868939) (lf 1026938369496236039) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279119897) (lf 9371954915616207143002) (lf 66524279119897) (lf 66524279119897)) (node (lf 1040463) (lf 91269531746326) (lf 1040463) (lf 1040463)) (lf 139105000128748)) (node (node (lf 125906229469349) (lf 123156980039726) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015844192430) (lf 16845553686) (lf 105015844192430) (lf 105015844192430)) (node (lf 108807456308923179341512744) (lf 103365904662576) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 9150566947541339553850) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 15235317828) (lf 62127843434569) (lf 62127843434569)) (lf 17114718383)) (node (node (lf 14161240211) (lf 14630469637) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 1026938369496236110) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 7305739393590442262542) (lf 66526963769417) (lf 66526963769417)) (lf 7986798647)) (node (node (lf 103364428988556) (lf 1135030260460388448) (lf 103364428988556) (lf 103364428988556)) (node (lf 1116994424494424216) (lf 1022431474018287628) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709555343520) (lf 96767358402586) (lf 123709555343520) (lf 123709555343520)) (lf 3211529)) (node (node (lf 127005338427555) (lf 9372026949020989390894) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940565910847266820) (lf 1022421579755667488) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9150666052579048063176) (lf 127555697705016) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211601)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 1080962874132299828) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 16845668388) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 127557308317776) (lf 1941675) (lf 1941675))) (node (node (lf 11610988683) (lf 1080959577141149742) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 16107044948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1859676) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 1677910037) (lf 16912523388) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 1026940568519524436) (lf 34638441930775) (lf 34638441930775)) (node (lf 137453652033738) (lf 6789122476433113088020) (lf 137453652033738) (lf 137453652033738)) (lf 13872496542763149099064)) (node (node (lf 516119) (lf 125355869110316) (lf 516119) (lf 516119)) (node (lf 68723570860085) (lf 16845488142) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 127554087092256) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211553))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 131953610063926) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 1022435874480783408) (lf 15638143177) (lf 15638143177)) (lf 7315693613)) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 136354072559706) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726246480931749908) (lf 114358605185036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1859763)) (node (node (lf 12416458905) (lf 117656804573268) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 8265123247394833252438) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620431) (lf 127553281785876) (lf 8523620431) (lf 8523620431)) (lf 1007675)) (node (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1022407285433204758) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 127554355527716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569))) (node (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963874826322060) (lf 1022425979681292348) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 7584210991)) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 138553901154406) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 6493974567954688507918) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16712114357)) (node (node (lf 12684894363) (lf 1135024762902249558) (lf 12684894363) (lf 12684894363)) (node (lf 101717107974313) (lf 8855464099248444571744) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321697) (lf 101165136543766) (lf 6510321697) (lf 6510321697)) (lf 2089087)) (node (node (lf 8412526037914533249156) (lf 138550143057966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796011694) (lf 1022420479841370138) (lf 139650796011694) (lf 139650796011694)) (node (lf 128108608659625) (lf 114361021104176) (lf 128108608659625) (lf 128108608659625)) (lf 3506491))) (node (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 9372026955618059157562) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 101553901350691461298454544) (lf 124807858061382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13577312605488510992432)) (node (node (lf 83418980840614172431630340) (lf 15033171973) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 1008926169741606990) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 103363622961166) (lf 123709622509769) (lf 123709622509769)) (lf 16712130775)) (node (node (lf 4228128795) (lf 1135033558995271782) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665770) (lf 1022399588314824718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 107762474844186) (lf 1876195) (lf 1876195)) (lf 3326217)) (node (node (lf 8486285992611741450374) (lf 12080234548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1022435873407041568) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 114361826410556) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 125356405981236) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1022408385884373028) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 118760007204926) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 11543830572) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 15301640270) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206673) (lf 124808529150032) (lf 15101206673) (lf 15101206673)) (lf 132506789224625)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1035951066443415630) (lf 103915996881045) (lf 103915996881045)) (node (lf 136904298930329) (lf 114358739402766) (lf 136904298930329) (lf 136904298930329)) (lf 16577781975)) (node (node (lf 4228128783) (lf 7895990184446622285868) (lf 4228128783) (lf 4228128783)) (node (lf 105016045559963) (lf 1130494775464869902) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 91270202834976) (lf 57731139018789) (lf 57731139018789)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 9150620987438333214772) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 1130512369261789222) (lf 7047094345) (lf 7047094345)) (lf 1859787)) (node (node (lf 81605370723237347941498886) (lf 12080701492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 123159664394326) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972369477) (lf 6493893502061884063756) (lf 48933972369477) (lf 48933972369477)) (lf 2007267)) (node (node (lf 5972893717) (lf 117656804573262) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 1117015860944044116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 68725987057755) (lf 6789149498030877360148) (lf 68725987057755) (lf 68725987057755)) (lf 136905641107641)) (node (node (lf 15100813465) (lf 963864884029276204) (lf 15100813465) (lf 15100813465)) (node (lf 12685107381) (lf 1022408384810631188) (lf 12685107381) (lf 12685107381)) (node (lf 61029808136231) (lf 96768029491236) (lf 61029808136231) (lf 61029808136231)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 8855401025763917086774) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 11812167728) (lf 1794251) (lf 1794251)) (lf 16175177901)) (node (node (lf 9731956877) (lf 981884783251111990) (lf 9731956877) (lf 9731956877)) (node (lf 1080961228892078224) (lf 131956428636256) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839052823) (lf 5903633721598635327502) (lf 5839052823) (lf 5839052823)) (lf 8121131109)) (node (node (lf 6107389979) (lf 126452763508820) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 9298167937122211463254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745559) (lf 84672461881366) (lf 745559) (lf 745559)) (lf 2072701)) (node (node (lf 99517145063587) (lf 100067235512366) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216672815) (lf 1022420479572934678) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498665) (lf 101166210285606) (lf 57731273498665) (lf 57731273498665)) (lf 3522869))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 1026922976333381690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1130531062436134972) (lf 5436465227) (lf 5436465227)) (lf 8523735087)) (node (node (lf 10403094675) (lf 1105998) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 138555109113976) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 8560009904213916385294) (lf 53332287348821) (lf 53332287348821)) (lf 8121147495)) (node (node (lf 12684894357) (lf 1135026961925505114) (lf 12684894357) (lf 12684894357)) (node (lf 136901614280873) (lf 1022401787203895308) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555735073) (lf 114359276273686) (lf 53332555735073) (lf 53332555735073)) (lf 140204511772862)) (node (node (lf 56628540203047) (lf 1008901980485746734) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1044959918455324698) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 103366441533496) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 138550545711156) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1130506871569350692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 118760409858116) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 11678048302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 16912449614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898621072) (lf 118753900331096) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1085498367919390896)) (node (node (lf 118209782145171) (lf 16107217008) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 1035953265466703950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962432152) (lf 127552879132686) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 66528440295481)) (node (node (lf 4228079639) (lf 8412535047308448284716) (lf 4228079639) (lf 4228079639)) (node (lf 9224227824150620029098) (lf 1130512367651176462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 7010609512704666730528) (lf 130307766132933) (lf 130307766132933)) (lf 3277077))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 12214452278) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 15235072038) (lf 14564270279) (lf 14564270279)) (lf 1663147)) (node (node (lf 95667109314694) (lf 98965106884660) (lf 95667109314694) (lf 95667109314694)) (node (lf 91882494582086001678942224) (lf 136353804124246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 6493974566855176880140) (lf 51133264076869) (lf 51133264076869)) (lf 2023651)) (node (node (lf 10268893333) (lf 126452897726542) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 1135032458745249876) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510305367) (lf 101165002326036) (lf 6510305367) (lf 6510305367)) (lf 1121531563521802424)) (node (node (lf 2617548835) (lf 1008900880974118956) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 1022425976996937748) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777063) (lf 103365099356196) (lf 131407277777063) (lf 131407277777063)) (lf 3440941))) (node (node (node (lf 598023) (lf 3424627) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 9298239977124063477814) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415749) (lf 1130512370469748792) (lf 14027415749) (lf 14027415749)) (lf 2072813)) (node (node (lf 10805715085) (lf 1026920779659116598) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7305586271203111387150) (lf 135804250415303) (lf 135804250415303)) (lf 8389566549)) (node (node (lf 14698111115) (lf 138547525812308) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 8412724223781565628506) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523538511) (lf 720658409925640214) (lf 8523538511) (lf 8523538511)) (lf 14020088513050675216444)) (node (node (lf 125906229436579) (lf 11677630510) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866551) (lf 1022435872735952918) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500738633) (lf 11140825126) (lf 66527500738633) (lf 66527500738633)) (lf 3227961))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 8855401027962940342330) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 16845881406) (lf 43435743043599) (lf 43435743043599)) (lf 16175194287)) (node (node (lf 12013723795) (lf 14362001413) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 136347495596110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 7231871352502177021966) (lf 53332287332377) (lf 53332287332377)) (lf 8523800663)) (node (node (lf 87971266199692) (lf 1035951068658057312) (lf 87971266199692) (lf 87971266199692)) (node (lf 1116994424628740248) (lf 1022420478901846028) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101264032) (lf 720660608948895770) (lf 15101264032) (lf 15101264032)) (lf 3514795)) (node (node (lf 100616656707747) (lf 8486484154289517969454) (lf 100616656707747) (lf 100616656707747)) (node (lf 55531042054213) (lf 1022413883174158368) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899561) (lf 108863999754296) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 1135006070466002996) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 124805576359972) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 127556637229126) (lf 1941731) (lf 1941731))) (node (node (lf 1206988890263601156) (lf 981880382318559237) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715651750) (lf 15033172052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 16846094424) (lf 6107619411) (lf 6107619411)) (lf 958515)) (node (node (lf 963870386017198214) (lf 16643981319) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 981902372551442516) (lf 1499191) (lf 1499191)) (node (lf 6241869851) (lf 82473304375316) (lf 6241869851) (lf 6241869851)) (lf 13872496543863466033208)) (node (node (lf 516123) (lf 117659287601196) (lf 516123) (lf 516123)) (node (lf 9224227823600260169882) (lf 124804099964942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 114359947362336) (lf 134705543946405) (lf 134705543946405)) (lf 3211543))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 123157516910646) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 1022425978875985968) (lf 15638012101) (lf 15638012101)) (lf 8389533805)) (node (node (lf 3288473615) (lf 1116991671687872519) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849681) (lf 125358956118106) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400632900) (lf 103363488743436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056403)) (node (node (lf 10805780629) (lf 138547525812302) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669479) (lf 1135039055815114836) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272591) (lf 114359142055956) (lf 6510272591) (lf 6510272591)) (lf 1024123)) (node (node (lf 12013838499) (lf 9298140892434703007788) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 15234924564) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 8560262117887677497380) (lf 135805189808295) (lf 135805189808295)) (lf 3408175))) (node (node (node (lf 335897) (lf 3375481) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 119859250413626) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906513037) (lf 12348842040) (lf 15906513037) (lf 15906513037)) (lf 7584211047)) (node (node (lf 14027071633) (lf 1144014369970962486) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 139653278580836) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7231817309306648477710) (lf 135804116066455) (lf 135804116066455)) (lf 7852433461)) (node (node (lf 981886983751221386) (lf 1026938371845161046) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 9372026973210245202010) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 96767089967126) (lf 1843297) (lf 1843297)) (lf 1139548161054703804)) (node (node (lf 125906229502117) (lf 125356003328046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 1022405086678351898) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108807751488355205353373736) (lf 104465416306736) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 9298140900131284402234) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 16845930564) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 14630821978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1035945568885194830) (lf 101716973740181) (lf 101716973740181)) (node (lf 103971162662587912732344344) (lf 7674674275065304383502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7986667575)) (node (node (lf 103364831641740) (lf 1035953267547095140) (lf 103364831641740) (lf 103364831641740)) (node (lf 1531963) (lf 1044959917515800588) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 101165404979226) (lf 1859683) (lf 1859683)) (lf 3227913)) (node (node (lf 127005875298467) (lf 102266661453876) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369543875) (lf 1022424878290599968) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063144) (lf 104466221613116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244369)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 1116991671688134708) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1022413883576811558) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 14496268376) (lf 1958115) (lf 1958115))) (node (node (lf 11611021453) (lf 1116988373152940039) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 16643981396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 2056284) (lf 14698569923) (lf 14698569923)) (lf 811059)) (node (node (lf 2214797335) (lf 16912539772) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 1035947767908483156) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453652033690) (lf 720657310414012436) (lf 137453652033690) (lf 137453652033690)) (lf 136905775456473)) (node (node (lf 516111) (lf 131952938975276) (lf 516111) (lf 516111)) (node (lf 68723570860077) (lf 1022399588717477908) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 6789149506826970382372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244321))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 138550679928886) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 124806381666352) (lf 1663051) (lf 1663051)) (lf 8389500973)) (node (node (lf 5435957261) (lf 100064484245558) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328744) (lf 138553095848026) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 118756651761676) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 14563942553) (lf 119855827861588) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 8412697199984778100822) (lf 105015642742935) (lf 105015642742935)) (node (lf 794703) (lf 5903651740395191353366) (lf 794703) (lf 794703)) (lf 2072827)) (node (node (lf 55528894341157) (lf 8855473077860397006892) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 1022408384944848918) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 96768163708966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873))) (node (node (node (lf 1253511) (lf 3473785) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 131953878499386) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332376204) (lf 1130512370738184252) (lf 129756332376204) (lf 129756332376204)) (lf 8523735143)) (node (node (lf 1812111379) (lf 1135009369739460666) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 6789122473134578204686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980549861)) (node (node (lf 10403094669) (lf 1144031962157006934) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974297) (lf 8855473106447699329120) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288977) (lf 103364159832086) (lf 6510288977) (lf 6510288977)) (lf 14093884496544902529086)) (node (node (lf 8412526040113556504708) (lf 139649654702126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1022425977399590938) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803303) (lf 118759067680816) (lf 136905372803303) (lf 136905372803303)) (lf 3522875))) (node (node (node (lf 1812062219) (lf 100064484048903) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 688206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 1044959921408114758) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 111225344864161882050265136)) (node (node (lf 10182981059645284720644) (lf 15033475168) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 1080983764853276750) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930391) (lf 104463134605326) (lf 136904298930391) (lf 136904298930391)) (lf 16712130743)) (node (node (lf 270363) (lf 1135043454599921784) (lf 270363) (lf 270363)) (node (lf 94905178124558541550665754) (lf 1130485979371716622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 114359544709146) (lf 1892579) (lf 1892579)) (lf 3195149)) (node (node (lf 8486322021408760414342) (lf 12080283700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151028807) (lf 124805307924512) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150666052578913616040) (lf 118759872987196) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473749))))) (node (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 126455917625396) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1022413883442593828) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 12751437886) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 1026915281966759980) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 15435874382) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948497) (lf 1044959922079203408) (lf 16174948497) (lf 16174948497)) (lf 1085498367919587536)) (node (node (lf 3691192343) (lf 15436128358) (lf 3691192343) (lf 3691192343)) (node (lf 134702322458773) (lf 1080987063388209230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454570696) (lf 972855591012335630) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16577781943)) (node (node (lf 270351) (lf 98967589650476) (lf 270351) (lf 270351)) (node (lf 103916399648923) (lf 1022413881966198798) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280644) (lf 96767761055776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 9150666023434607001652) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (lf 1859755)) (node (node (lf 783705509597364358) (lf 98965106835508) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369429) (lf 78074720927756) (lf 48933972369429) (lf 48933972369429)) (lf 2007251)) (node (node (lf 3825475609) (lf 119855827861582) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 1035953265466703956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605909) (lf 7010510426915794632724) (lf 68725718605909) (lf 68725718605909)) (lf 136904835801273)) (node (node (lf 15100813457) (lf 1080958476085739564) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 1022413882368851988) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 7969822192339821985828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8855419040162426601526) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 16845766704) (lf 1663115) (lf 1663115)) (lf 16980484325)) (node (node (lf 10805715087) (lf 981884783385329718) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 6124994650483552600078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121131093)) (node (node (lf 12550627475) (lf 126452897726548) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 9371954913417183887446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523571279) (lf 6789122477532624715798) (lf 8523571279) (lf 8523571279)) (lf 68726792364093)) (node (node (lf 125905424130211) (lf 819750794927980590) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341879) (lf 1022425977131155478) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642343) (lf 103365233573926) (lf 66528037642343) (lf 66528037642343)) (lf 3424567))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 1080966172667134010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 15235252284) (lf 5436465223) (lf 5436465223)) (lf 7449731119)) (node (node (lf 12013707411) (lf 688133) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 139654620758136) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 87970459942926) (lf 66526426882133) (lf 66526426882133)) (lf 8121147479)) (node (node (lf 12684894349) (lf 1144034161180262490) (lf 12684894349) (lf 12684894349)) (node (lf 136901614280857) (lf 1022407284762116108) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287299617) (lf 10067083286) (lf 53332287299617) (lf 53332287299617)) (lf 140204511707326)) (node (node (lf 88858040197222780681601030) (lf 1135002771931168814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 16845586458) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 104465953177656) (lf 132506789388489) (lf 132506789388489)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 139650057355316) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575462789254) (lf 1022425978070679588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 614443) (lf 13154091076) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 95666571952174) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 17046683726) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 124809066020952) (lf 1728595) (lf 1728595)) (lf 1085498367650955440)) (node (node (lf 819738705199775878) (lf 16107233392) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 1135033558256894030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9150593986187843141784) (lf 5682272796012252938260) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 66527500640313)) (node (node (lf 221207) (lf 102266124582956) (lf 221207) (lf 221207)) (node (lf 9224227824150620029082) (lf 1022431474152505358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644037) (lf 103364830920736) (lf 134705812644037) (lf 134705812644037)) (lf 3293461))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 12214501430) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 16845684774) (lf 15638012103) (lf 15638012103)) (lf 9224444023323630321834)) (node (node (lf 1187857) (lf 1026919680013271092) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 138552827412566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076821) (lf 90169349013516) (lf 51133264076821) (lf 51133264076821)) (lf 2023635)) (node (node (lf 10805780631) (lf 131950321729614) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 1080990361923141716) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510305359) (lf 103364025614356) (lf 6510305359) (lf 6510305359)) (lf 1121531562716496056)) (node (node (lf 2885984291) (lf 1135001672419541036) (lf 2885984291) (lf 2885984291)) (node (lf 16980091061) (lf 1022435872601735188) (lf 16980091061) (lf 16980091061)) (node (lf 135805324288167) (lf 104464611000356) (lf 135805324288167) (lf 135805324288167)) (lf 3457325))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 12482887738) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415693) (lf 101161714286648) (lf 14027415693) (lf 14027415693)) (lf 16980484269)) (node (node (lf 11879456909) (lf 1035927978779656246) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 131956697071716) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 675618015605342222) (lf 119311441649815) (lf 119311441649815)) (lf 8389566517)) (node (node (lf 14698373275) (lf 981902375571374166) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136297) (lf 8486511200076538052698) (lf 66524279136297) (lf 66524279136297)) (node (lf 712783) (lf 8560009908611962896406) (lf 712783) (lf 712783)) (lf 114852565098911132447113276)) (node (node (lf 99517413531813) (lf 117659421818926) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 124804636835862) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500738601) (lf 127554489745446) (lf 66527500738601) (lf 66527500738601)) (lf 3277113))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 8412697184591615311930) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 1022425980218163268) (lf 5302181903) (lf 5302181903)) (lf 17114718439)) (node (node (lf 14161207443) (lf 14362386518) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 138546787287118) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 91268994875406) (lf 66526426865737) (lf 66526426865737)) (lf 8523800631)) (node (node (lf 103364831690900) (lf 1080987063388209157) (lf 103364831690900) (lf 103364831690900)) (node (lf 9150418326558640242840) (lf 1022421578413490188) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 15101198496) (lf 87971265249306) (lf 15101198496) (lf 15101198496)) (lf 3383707)) (node (node (lf 127005338443943) (lf 9298140893534214635566) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868501719538221060) (lf 1022418281220735008) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136905372803273) (lf 118759604551736) (lf 136905372803273) (lf 136905372803273)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 981883680853753908) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1044959919126413348) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 118761215164496) (lf 2056429) (lf 2056429))) (node (node (lf 1206988890464952324) (lf 981880382318559239) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781442908838841073806) (lf 15301640276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 127558583386204) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 963870385950048390) (lf 16644104312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772796967) (lf 1026938369496236116) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586635) (lf 5903651739295679725588) (lf 6107586635) (lf 6107586635)) (lf 113643491687329514818043960)) (node (node (lf 4228046863) (lf 119858310889516) (lf 4228046863) (lf 4228046863)) (node (lf 1548349) (lf 1044959917650018318) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 118757993938976) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277079))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 125356540198966) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1130512369932877872) (lf 14564335817) (lf 14564335817)) (lf 7584194605)) (node (node (lf 5435957263) (lf 837769595174993974) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833321) (lf 126458467762266) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 104463000387596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056371)) (node (node (lf 12416393365) (lf 139647037456462) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 1144046255204073556) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620439) (lf 118757188632596) (lf 8523620439) (lf 8523620439)) (lf 1040507)) (node (node (lf 12013854883) (lf 9298167914032467279916) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 16845537300) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 118758262374436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440943))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 123157785346106) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756332376260) (lf 15235219512) (lf 129756332376260) (lf 129756332376260)) (lf 8523751535)) (node (node (lf 14027202705) (lf 12483338298) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 131956831289446) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 693632414114856974) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980582645)) (node (node (lf 10805797013) (lf 1035945571099918422) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 9372081016405773746266) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321753) (lf 7305739397988488773654) (lf 6510321753) (lf 6510321753)) (lf 139105000128700)) (node (node (lf 6641602578041397330052) (lf 131953073193006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 1022407285701640218) (lf 139650796044470) (lf 139650796044470)) (node (lf 132506789404901) (lf 107763951239216) (lf 132506789404901) (lf 132506789404901)) (lf 3440955))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 9371972912422530613306) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 1022431477910601798) (lf 62127843434513) (lf 62127843434513)) (lf 62129454063665)) (node (node (lf 10182836929063844724740) (lf 14630469639) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 1135024762163740750) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297584074776) (lf 101164599672846) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114800375)) (node (node (lf 2214813719) (lf 1035953267681312868) (lf 2214813719) (lf 2214813719)) (node (lf 34638710399003) (lf 16845471756) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 103364428267546) (lf 827491) (lf 827491)) (lf 3260681)) (node (node (lf 127005875364007) (lf 837768491972378676) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 1022425977802244128) (lf 15369576645) (lf 15369576645)) (node (lf 8855486620552901755048) (lf 107764756545596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 1135006070466052148) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1130506871703568422) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 15570108508) (lf 2056431) (lf 2056431))) (node (node (lf 1187981) (lf 819754097153851444) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 16912449620) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 15571116136) (lf 14698569875) (lf 14698569875)) (lf 111830139851395718072385586)) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 34638307581975) (lf 1117012562409111636) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453651968154) (lf 87970862596116) (lf 137453651968154) (lf 137453651968154)) (lf 136905775325369)) (node (node (lf 10551816850932691550222) (lf 136350985551916) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 68723570810925) (lf 1022401787740766228) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 7010510435711887654948) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 139650191573046) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1044959919931719728) (lf 6107553867) (lf 6107553867)) (lf 16175177957)) (node (node (lf 3288604689) (lf 100064618463286) (lf 3288604689) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 139652607492186) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401671) (lf 127552744914956) (lf 5973401671) (lf 5973401671)) (lf 9224480056518695862450)) (node (node (lf 14564139161) (lf 123154362794068) (lf 14564139161) (lf 14564139161)) (node (lf 135802505322647) (lf 8855419057754612645974) (lf 135802505322647) (lf 135802505322647)) (node (lf 1040481) (lf 7231817313704694988822) (lf 1040481) (lf 1040481)) (lf 2089211)) (node (node (lf 88253503491431971867082756) (lf 98967723868206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 1130494776001740822) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 7010591501604692099110) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 129755929673868) (lf 1022435875286089788) (lf 129755929673868) (lf 129755929673868)) (lf 7449927759)) (node (node (lf 3422724115) (lf 638981) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 136355548954736) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 6936696425724523053070) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16980549813)) (node (node (lf 12684845205) (lf 1008926172358901850) (lf 12684845205) (lf 12684845205)) (node (lf 136901614297269) (lf 9372081019704308629600) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288929) (lf 104463671476246) (lf 6510288929) (lf 6510288929)) (lf 140204310388927)) (node (node (lf 8412526040113757855876) (lf 1035923578652573742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 1022431474957811738) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 11811913776) (lf 132506789404873) (lf 132506789404873)) (lf 3195197))) (node (node (node (lf 9597722763) (lf 8926167047) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 14362001486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206729) (lf 15235334214) (lf 15101206729) (lf 15101206729)) (lf 13577312605488510795824)) (node (node (lf 12147925139) (lf 15033491552) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1135026961187029070) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 107761669537806) (lf 136903762043081) (lf 136903762043081)) (lf 17114783975)) (node (node (lf 2214780943) (lf 1144050653250650119) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124558541550600218) (lf 1022401787338113038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 10335518746) (lf 1859779) (lf 1859779)) (lf 3244301)) (node (node (lf 8486322024707362447494) (lf 117659824472116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 56630687948871) (lf 1044959918857977888) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 12617220156) (lf 909421) (lf 909421)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p23949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca24b1c7a10baa2c84569874318d2258c15c8af296431e842ea862b0c3e1d0c3468ad318d2258c068826b15e729641ce899a92c7240c482807692c3035403b409d8f42175435586a30e5617c42f78c6912c202741cd8ad292c31d0c52c409d8d6e1a8c502830d15a600cc315839d120a266c03b82b9013a09aa3d0c5d50d6e1aac3a186a31256179463487a10e5a316409c830d176e0b9450247a18bca2b4c2f287a092571aac3518729027e1caa3d0ce61073629622eac6ab0d46175439689630f4204f460147a192c61a8c35585d50e5617bc2f88f0715a6300c4b0861f0d1a322c3d080d300ee39c40218c81173611a449549638d461aac2ea872b0bba17bc2f8872d1e0e2b4c3a0861f12c62bcc3468c8b169a13f45904b4d8f422d3403b8e7112ee25546408f0f87fe24aa5a6c0cf10612cf62b28c9c95e717bc2f88961993a1d0459e87410a4e121c4b0496392c61a8c35585d50e5617742f7872d1e0e0174280813315e62f4a59ecf0f1637149458d4af38e82103c6408af3098a2cf2590cc9d0aca2d342938b2092c73c1c39f8ad492c3258c4b0807695e7150c2a38af29e1b079439f874307aa3c32788ce630ee53c360ff8c208bab17543938c951e0e2b4c30f8f0d0d1a3c446018f15193a3c5c2928f0e9e2f1d0458d4f15993a12bc0b28bb69e23187c3468c950e823c4464e85630a4e120c5a647778eee03e441e878c9e2713e4749c0571d26201a788c61f0d1a325464e85631e1f120c5904f0d8baa1c9c64a8f070d0a3c340b38169193a300c2b98bb70ac612bc5904f0d8baa1a14418c62908b91e8631480370062116a2eacf070d56187c35186750e161a243438729044e035c21b813f19423c34123825f04b22ddc60d802904223c3c2ea883110c21e840e081ad185e240c73d4f0f883610846408c75009200dc03b4f0d844e1d0c1d982bb06be3c34481862b0c3e39ec03b804305393c3639f874307ad1e8e42987a29e0f1acc30f87430d46179478386890b3209641d94f0b819601da784c13f00ed2bde2a38af69e0f1acc35586db0bca1cac17d859886ff08c41ce837e9e0b125c1f384089e073b9c290862f093e127411e8f018472009241bc3a7106d3bfe16f82dd1d893b2e39f86731d951f763ee87e510293bf639f86ff0cde1d8a77dc0d303513b6676c87629df304fc1138ef781ae01da77ac7e50fb93bce3e48ef1908e20ba751c73b07763a8a438c73b059a0ee41bd475d90e21f4c39b875d0d360dea777ce4b10c53bb633d829f05293bae761862e9dd303240544ee78c4a1ae42904ee587fe169a763c5f51c53089c1b94e278e86389c1c98e2905ba0b7c7634ee39d26015a713c7430c5a090c1228e269dc31e743e6c8530f991f4640d87d09dbf1d0c1e787669dbb16c42fc4edb8c861a1a76cc6b107193b5e41d86109dab19ac3b04ed38eae1a9c28d48658e021d823b5c76b10c91dbe3b788630e953b46120862e901b19444064ecf84760e9c406c0a104d5142e439880c8a0f03ac08b44df8a0e01cc28542c184520aea15ec2c100da0af226cc4df0d5e1362766c7370dd619743ae45ab8af216aa765c3cf0ec53b261e88762906b15f42c081fa90271dbc41a86108edb1db4409480f90ce203a763c44b08920092762c44708860092761c57f0b020092760c64d0eb13afe33d8ebd90ca219c4204ebb9c5620fa754c6371d523ae633d87b310e620fa75bc6511cf93ad632b8eb38e6e1d72758c57b0dba191c2cc4eaf8af6192c73e4ead814209a2755ce9d10e11ede2d487b7105b216c4164ea9845e0a8413e4ea7874e0e321b6c36d0c213a96050826c9d470b341bd4ea1892e138274fc80d1d3b21cc43147b9908e1ee274dc0ad0156006403581109d3307e433881fc9d2f038c081435786ae3a5602b87cf1d2720f43bb4e9185b61afc07783448b5b0f7c205428b808e16b414581fa9d1f00d410c81b103b50c4e197836886130c2435483129d1b011c10d828703f1147624b851c81cf03a407386be9d170b441c64e89821e1c240884e258e0e3892743c6b10d7a135a742c033026e01da739c5b1085e39ca741c1b103b13a0602483e5081139fe214842b08ad39f63a1823b0c5d39ce0238e729cf7011c10e80769cf30f4c33983d69cef084c1aa4e75846e1944732c4450c5d0aae73282aa8f7721843dd4e7383fa008c2064e71809210bc03b4d9b9b3619dc6ca4e6f84be0b12736c57d0e7e1bfc35f4e6b82ae056c1884e698ca2099a733c16302ce0c42732c7bb1cc721843d04e5b808e396a72ec2191cb939861b385e51409397e09d81a89cbb011c0d881fc9cb707f400780769cb3011c10d81fe8fdb217c3f64e578ada15ac0d281a71cab11fc03b4e538e7a191c36e87549ca310e403b4e4f909a216c3eb4e4d80d61422725c8730fa5392639b82cd0dde0e0c71b875c9c6315dc369863b1c61391e16883109c8b15ec2cb4e438e121afa720c741088a148271fc4330e5138f61fa80249c771b3c31e839f0e9538e6222845e9c6f21d471ac8670fa938ce165837a9c6306f42c5483784760e421b6c867106d0dae1b6807106d538be1ef84290db20fe2716c739028a0dfa715c87310e138a629086bd0725389e290849d093e0092712c57d0ce207dc2de4e2387ca1042710c7030ed117d60358071058917ce2f980750be9) (q (ReplayFast.packedGroup 6 0x36746e185851b811dd633485b88d5715ec355473385ae0d0a355c6d90bca165a28bc3a704d9027604e8031006e18a422f447d908e209215ccc47183609345bb42b58e7e1d0c14683d884eb0f1c51541ab90a61dd402b409d88fa1a8c3558b210a2e17c430f82750d1a027415c888f117e17742df85830e661adc33a870b1916300c4028727056a01dc280813302722edc4b18c81082e26040158bd3007a31640938c8b0182187c346892b048e0acc46a802303560fe44fa8c1b041e0b9c578c0571e2206fa4fac62904b6116a4c0c6cb0c7215dc187830d03760e5c2c4874b12f7208c42d886892571d0c4954963976e00ac06086b70e861a8c206802307be31d420e88d505660764187892b876614b463448d597a600f462c812703f630bc18e820906ad0ad606482b517361cfc3a1818507b231b2402cc8b0d461aac45f8c0301821c2c64a84230252159c23d87f510a6201427c84f7097a235420683df18ea12b464e48d5897e320223ec6a30d562c8428b85f10c3e09d4346888f117e177433a870b1916300c060892b192a04a42b388d51916325421184bd09ee201442987f508f9253e09880769257322c495850100ee03242358b9a9257322c46ac40f08ce3202463c28703f522fe3d085d50e591e4e42f87929127141403b45d582761752447c0430092223c3938893118e22fa425c86710961a7a463cc8b190211a45cd48bf8d6a011402486ab09ba249464a84c31901224e0228bd2911f011c02287410e7e1adc3558347111e2f4c449831d18b1224e0238c2e911f23544638547117d09d604e85171642121c13a452d8a5a263c1cd89868a5b0e741cf89f484eb1aac351852d0e5a1a142ee85f10b06311c64a888f00ee3a1408c8367027604c41b18bb718062f4c01580db017e00f413a892b03fa3a3c0118c1b07f2083463a841f09621dde3bb805684eb1cfc3a181ff07aa30bc636831f04ea2712447cc95188e1ad4355862b0c3e0114021804700922f4c5cd8c2f052e320426e82770986224a3ddc88f01f21e26401877d90c21e22158c77d0f760ac2447c41f09f1222657b87728a6f1e740d1452d890e1c9c34285f10c56187c296850509fa2d0473880450086011c14b88890a6e2f0c5be8bc904ee11bc4474537808614dc4a78b8c8a6f222429b894f898a253a29bc0450d561adc02383470c3e18ac0218297186e14dc626494f8e821cfc492895d0a8e253a444c047008601145c28bbf184a131423789248a5b14b430f80430c56011c14b80450d561adc1a38c59188e2f4c5cd8c2f0a6f0c7413b88888a5b01dc280873f0a6e258c296852f0a622be24b1c963161615045a345378e821cfc29b8b5315f6153459d45378e821cfc29b8b430a6a2c0229bc5370a762bc24b1c543154915c6559852715290ae628b85dd0be22c843a0873f0c3e0ae4346897b13021aac351872d1682258c39f8743168a01dc065857107b12d162808b448ae318ac30f829712c61cfc3a183d7067a15c25a2c13d168915c635587410d6a1d0c2b884e10816007401081551736064c5f34b4d8266043a5a2cb4518062d2e2ad8c9c968b1d0439f8b5f16a2150c5a24b418a0a2cf62458076930325944c084830a6225ca4b1c6ab0d461cb4636873f0d6e1aac3a183b5167a2d0403b8133068a258a5a0c3b50c56187c5a5497b8c3e0ae434685170be22c84315897b076a2cf45a0836300ee2d2e06582990e7e1d0c5308ae9077e276a5a0c73f0e86258e4b18ae8967b0ed439f86b70d561d0c0228047130223741a483bb11a51f1e42d87c692f7145c2f88b21167a25ec5a04b3d8c3e0ae4243868c96271b4c584c85b109b213434f497b86c61cfc3a183d718d91e1642f878492571cfc315861f0e860f5c14a45718e821cfc4bd8b57162615045a542b98a2e027459086ab0d461a14495872d167a0ae409d81310ae1258e53083bb147915c635a86ab09b62abc29b854d0ae22c2215cc5f10d562cf43a086b505720ad403b8e71008a13744bd42b98be2177435586a30e5a2cf43a182b906be298448e896315b628f41df8f0c85730ae45a0c91d00ed0ae62c187430572077c5308743076626845068399037a3032495c92b167b1cfc574492b8e8224ac27e897a95ff1fcc57bc8610ef925ee4bd854315ed25ee5a0854d15fd24ae3a0897b16a22594495497b8a622b224b1c077056a276a495cb210a2e1a142f887a119162cf460147a1827a175606980768a2f027459086b30d56187c35186890d0e1cac495822701ae145c3d080771cf601242dc85d512f5145e28b87a1806a00dc6508c1b0b0a31d228bc6cb0c72035c35186ab0e5624ac2bb85168bab328461785a31901145e30f86b30d5639ec2dc822700ee01243a0873f0e661d0c49088d911f2242432e86eb0baa0acc4428231073a258c1d9835f11760b3428b8ea28bab1cfc49086eb0cba1d0447c874311b21ccc44683bf046617541af88a507360b2c1bd85178fb21f5c423885b1076213430885170d3d175639f89210e86236444683bf07aa22ec0f28c20813b2c8435986ab0c3e1d0c35185d50f4202742f286890d0e165c3958599044e035c01b80771cf601242dc891d11b224244b1839d073622140ea88a492c7319460f85a318b90276590861f013a258c11385f10d112c86355861f0d4617bc3438af3886e) (ReplayFast.packedGroup 6 0x175611385d486ff1cec1bf431382620c4a41ec0451d3520ce3288ea49053033c73745878aee161a07bc02b01ed169e2bc85a6838300b40e041c3805a070a0dfc02d037d0fbe01783ee87e300bc1f8409580520252048c0290121024e0148092812f00a404b410b807a042a07dc02b01f5029601d80a483d300fc0f441eb807e07aa0f3c03f03cd03f601580fc87e700bc1f940f9805603e2200c0410801100e02084028b5315e42d4482190ce20823bdc8730ef5207643988288fd320f43f447a5907a1e923c0c83d0f011fbe41e88328fcf214c3f3478b90a61e2a3f2c8530fdd1f163f287c48f631f943d847ff903a1ffa422c8471dad208e42388449037216c42c47c190b61f023fdc85b0ff5206642d88228fc71f8c40c47eb8fc61faa405c7e310151fde3f187f68fe31f8c3f847e190361f823dec81b0f791eae40d87aa8f4f206c3d3481790c2205a3efc8610fbd1ea642f87a88d3f214434f4839909e1a7a3bdc8490d3d184641c861080af1dec02b47798ef2015a3b9c77300ad1dc63b880569b7f06ec2c5437b8e760dea1c1c73b07050df639d837c87031cec1c047498e6a1d223a7c7350e9d146639c85188b1315dc2c4458b8aee162a5f3c04317cd2d360228b4c905f1cfc41747638e7e1d8a6d0c0431dd11dd62be87749b3f194476745178c86145a6cec0491e0920de3a188369adb1cfc76a4d6b8ce63b7a432c73f10c935360228e888517086c1454d49808e3a62693c0331d2d16b602485ac8a0f01142834ce38e7a3b0228ec7410a3933863a18e8a995f08647414ca1843e39ca0fcc04703f107ee02381fa83fb011c0fe4201808e0802206c04908191046024841088170124205440980921022207c049081d32560248e228ecb1cfc3b247678e7e1d9a3b0c73f0ec11da639f876899171cfc71041ff808e07fa0ecc03503b1147e3a0851e872b1d0c1ca451b8e82146a290c7410a411d5e39e8756837316040dc43e98afe0fa2056c043015916f62be85bc822301140884113808a044a08bc045022d045602281148157010c05540a78086029a054c0430151040e0198102821f011408745998af616622cec57b0b3916ee2be85ba8b7315f42dc45b78afa16da0ebc03503ad077e01a81de83b700d40ed41dd806a07721fcc03707f10e363a1838c871f1d0c1c743918e860e421c9c7430725320639a8e3a8b3715ec2cd459f8af6167a3acc73d0eb11d5639e87548ea71cf43a94c1b8086306a53ac73514e91cc639a87309677191459d4c658e823b9a41ac0471069317601b8e2e98b3093c1258cae989b04245554c37814e0214043862e985f2b844ed82a113413096206857f07ce1afa610c627048a090c35f8c1f8932126c01247bb824a00bc3dd465d8cba16a260dc0cb17cd303635286ad0e512f9e04380a8977f010c023829694eb1ce439d8a7496af1b642bd85990e56088c41d4b478db2179439447d58c7606f412947318e721cdc5ab436386c61f522cbc6d91c7e165a397c72f0d421cc2449c50311252d0635886a910771ca4395813f06d11f561b080768693011402383488fa733846a4818b1ad51dbe6b68d4d0316338a3aec5790cc21bcc0f285a88e971cd43ae46ab8d9618e404ec7350e95016648d8735006e1aac04e805916761f5448188a1110618e4365898111722f4c46b8231073a1f4c417891f0ede3a8a417c6f70ec51f4e1668b3b11060e7411880370d56240c36586390e6a0ed43e947d580b22cec48d80370d5600d4170890311060e7c0de8b4100b22df448f86f71d951f0e3e187af908e1eba28bc031006e120c230405980b218941eac031006e117a02cc0370d5600cc02c800f006a019c04e851710761d6c5a389031116235c45085770cca08cc1df898103f222e41ea8bbf0dde0b3448381e51b92367c2c285a9105620bc43388470faa1f247518321072e0d2c1844bd3874a2f2601980350db6391a41dc83b168e247c37b83d30ec52d1e019803511421b6c5a3483b9302228228bc0370d5601640078067107607e45df8bc90a2e1d6c03282e100ce0da402c800f03f200cc01a83d51116235c45c8907077e07945e945178a2e240a5e9cdbf1a4e0b9c6cf45179172222c48381e500b2019c00781f9006a145c44181bd1b412f2604e891f0dee3b523a6c7350e992f0e1198e32977f177437c8774907700dc35589030dfa246c170809d10762efc1d9803511060e7c0de8dac977f2e145be891e971b19a43444b85879a1d8a5bec55311c120ee48d86390aee1bf439a8031006e02745be8763123e222c3328b8511ae0e6c11982cb077e0dec3ec88471076184421e845e8ebb1d2c74e875c970b0b5c11d8ea696fb246c1da86390d9e1cd4445851711ae0e6c11982cb0fa70dec3b7c76f0fa51eee25887ba96ef132435f49818db626025afc73b04660edc1bd4517806200d428b4b51806600d45a3c2d1074a0c425a2c2eb104b209442387c296830ecc6d64b3b806200d4159823704d11eb6411885b0f592c86311868c94571ee43ec484d90b6123c4264889884622224face4f0d3d26060198035059e26023dbc6610de607943db82808f6721cc3d9498186be0c3a4b1c1bd181524ae1028c2a9113222402b48d580ae222404b48bf8cda09041e5829c8a2f08ec28b488f80c6019c15d47638cd61d8a402c035006e))) (q (ReplayFast.packedGroup 6 0xfd42cf50378ca209b2802c6c5200940d606780d708b540ce0638ed48d071a0c340862ea063111428f502f8dde3aca348c8550e291a3e34886130d1d40b6321902b89061a1a42fc57910bd37be1a68deea05304bc08850278e923b4c388502585921bd43bd4edf8cb215e42e38edea04720744314537835614da7bdc6fd1ef540862e587109ef71d0c7bd487b9dea21ec759501f84420aea80ed0030e213b663888ed90b4d406e759860906f5129e3e0881b16120bb42538714a0330b5c1c650178bae19a434350158cd6219241cc8451071404e11281dea0230b3c35f500f84620dea806c7070d7d402e0d881f8936f195c37185cb136e3aca76bc87910ee11f440d85890e2606ec76b4ff99ff221e2410c821108140267d08876a00f172c2c490030e2540162e58586a007208442b5001827a3ffe06a81a89ffb38ac7594ffb85aa03fc18645eb8c92115c22f8e4501a217b42f580769ff3208c33d4f3b84763cea7fbc6cf073602726dfc3eb1b7d3fd62d18e1e9fe304e42844f61829e14727a7c64b1e9d3aee3a18f60936f3aec33c49b58a5226ce3668748935f3fcc0998111169a132c19c8ff0935b0ce45a649ab935a26cc4d58525135d26ce2918529136926b64d689b30a4e26da7f9c0ed01de3fc6390871d0d7d09e613c81e69fdf044c7f6c0ef01da1afa7ddc1331f751186309862108b51166230861908b13fae16e824307253fa607b83550fa21e3a7f3c41507ba03e43f5c7eb07dd3f96098821d06660dba7d9c7a91f66079a7f1c61b0c5a11727f0c2ff02053f7e31f85f88f7b1b842cf42ad8ef21ef41564fdd8bf63f6e038850e9fb31b6c3944fd780d6143a7eac0d109193e260388f889fa71fac07c4fd18aba156470e4fcf8c26188422e4f6d8ca23db23f5c7eb0f213f3603a806d09193f2e39385fa9d7f18d475f4fc980ea0b0a7e3c7070ce207dc2dc4fc58c9e3dd22c6c58d07f13f0e77888389f83091c0ec40f181e21afa7dfc02108113ef606d80f8836b06d40ed4fbb899e04427dcc33b0d7d1e0e3d387829f6f164c1fc4fb581ba03e20f5c1eb0f521e7a7d9c271014d3ec61ef84e0814b01e40524faf80fe03140544fad8d761ab41a346978d2e1a747d5ceb31c6f38dc1bd4fa984763a9c1d382d105ba3e9e135826d0442076a75fcebf0e913e961868311044607627d1c6fd06852d3e0698e5e964714b450689a10732298258ecadb169e2c8c2928b1c969f14a42938b4e9f43206c3894f9f8bfe3aca4fac9f510913e763bd88549f37108c6434c2798f2309c2d18c90856b12bc07c40c981920a3415a88669f330cbc08a4f97865e04c41b84f958c7a1b3404e4f939da61d325c2c42917093e460d681be9f1f096c0ec4f8785ae3e1a7c6c12f02293e2e06380aa8f2b03dc3be87949ec709047b14f7d85ae0f347be8f7e87230e3c1c886b10c461da27c4c06b05853e1e1e58f8584820e527b8c6fd1ee13e0e075811084ff08bc13f4e8986be3a227c0c23b074e0e327bfc703079a1da27bec62307293dee16b86be9ee31b6c7b84f79837a1b4c2c44f7787362122744c2cf1d113dd636f8754909f1c0c339884e9ee71b945844f7186be1cb27b7c2cf06be0c2a7b6c2370c5d3dae0a283809ed306f41754f6783aa0c427b2c3a505a23c9c7a54f63874a33827a5c3a51e953d861688c2119c13d7e11082c29ebb0e1c35f4e978dc23a5a7adcc210725054e3b287670d62054a7acc6e11c893d5e37b87649eab01fc0124f538c7a1d227a8c12d021d3d3e0ea85989e9b1bcc0f2875d1de73bcc1904f4b85a20e3a7a4c231073a21c213fc0a30cce09fa7a3c77b10c53d1603a80710a213d0e09981148f8b0bac3e2869e9e8308740ff4eeb8b7e16620a9c623071905460a9815107163baa79fc13d0a2201bc0d44f3d82760dc279dc1d510653ce6168830c9d4f0e9c7534f37825e043a79ac1d51e67192c2cf4f318c920fe2797c6030e91389e0a78e269e5b111478a4f2b829e3902794c2d10d7d3c9e1c9824107b53c9643a8f238ed61d22790c6390d961d2278fc08501593c7611d8ce09e3707241334f19888a146a78bc6ff0cde1d8278ac65101421172788c7e50fe93c360518cfc90db3aac04e47ff8ffe21b2783c0cb05310df6165839b06f93c161ef840886fb0274777837c9e0705dc6af4ee981d63532773c3ef0fd6015a772c6470dba1d4a76fc85f0e223b6640e88548b2f17ac2cb43f78c920fdc7224ed786960c2a741c6471d053b5604180a69da71dac42b4ecf8262043a764c6d71c8d3b0611585f69d531b142e187129d4f08ec1c94ea5874a0e4a74fc22706d13a7614c829b047e07f274dc24107193a6604180ac855f1de43de82ae9d2f07541854e8b9d3e1d3a744c6db06191e4e08587930ee13a0e36e8e449ce7020c0544e718ce639be37b87609cc319cc4324e4f8ce61d9a724c0cb0155391e32687529c7f339c0c08cd09c7708840ef4e33845217da717c021021d388e075810e9c431b1c27587109b93136426b849b021d370e24b851a986f193c15e4bc384660e0a5c2c3df081923562738710918f00a446a48738e823c0a433c043186d21861508ea88b2f15ec2cb47b78af21eda42fc6f11dc9216e3a08ed290b31cfc76c48538776392232ec5790cb9214639f8b84909f1cfc76448498e762f0a423c047118d) (q (ReplayFast.packedGroup 6 0x41d603c9074a0ef01c403681a8a0eb02c404950738c92166220ec02f083a3b8a838c42d00ed09be38f872501cd0996132861b04dd403600f81f903f60b6c806506f8b2617e2836c13f06e1412e09f904aa0d710d41fc404d83ae01340ed5069827e1c9c21d850c881310bc2045067886614223f9c0bd0fcb01ec04940078fea1fcc3f28af7000e419620b8400a0c708ac03b5061827a031c0d4505f819a06a282ec21d06d1416e06380a8a0b3179482bc63f0d1141567f68110a0a70ce419f86bea0a304cc088504f81c60442198c33106521afa826c7030ec9412e1158372a09310dc2b4850e800f001c0495047801a004c03b50458016004403b5041882e119c23c4ee780d601bc288430380820f7477342f582060bd418186be9f6f10d47db503f843240fa3bbc02b0eed40f60998f829f8b00c40668076875b0eb47e2478381ba12cc7f34095812a1e0c7c84e8f81ba0b9c07b45918b223a3a3e8c7790fa20d527f2c07100ea0fe401081029f7301bc03683f90046076a7a7c0dd024a12bc3c4c0f90f1213d2782c0eb169939360378e4c9dbb08140d681c29d271234728c64308bd32862148f04990b035c7284c57805e107c7714ba5974a168c5d64c49958217045614c2b81063b0a13ac27514c60ee451f4275878209d25accb59181231241748ba8971f02cc5c74c25974204945fd4c1d8b8e2c9a602c0bd012d2cc62e38acc92572cc44958c1697eb0ba47c84bef825204845d74b9b806a00c41364b85818602d45c74b7385d228625accb5917560b8c5d14b5985ca0b9c6054b318422082c6024af1835a2bc2595c0b901822dca579c2ff0b29029e03f80a6944f289c61f82071855289e10a820b183928965d684c31739288e06e87ba936f01b4035837292ff30ac61f8277172d25e6039807506e525c631989b692d72cac2e08b3092d3170456c4953944a288c2e08a268b2b15ec2c085949297252c5ac85cb16b9252e2e185c716b51efe72587be928716145fa4933808200f45e349158d5a1ae42be857f0816137245ac4b3143122c664f8c930e1e315a2b3c43b0bf1159645885670aca323a458cc850ac6320a455c60f0a3122762bd8581044a076a43fc57b0afe0fe23f5c8210b0d1c8e2bd857d00c2017c2fb45b58af615f44b4896b0b8225c22d9c6ad0d4a10e457945958446076a26acbef17d20b9c5d0440585661a2219dc4390d0a0c1e06b848c860305340a48024836f195c3718eb282271b847a7404b807a012c66840fb9d2613d2026c64b1c89012e01f8cef0082340c0db804b066633dc02686db0dc203ec6848301085e10a4686811319fd0c0637086db007e33bc0208d03082233fc2d98d0d02271c3c26a894b19d212c41838cc281f704cc267842d0a19013601f8cef00960ccc67b81b70082340c6938cc3009a342409984cf085a143462e86d90e4233fc747833b1a1901366938cc3007e33bc025833319ee06dc0208d0301f612c467f8429009903ee01f8cef11560b9c6748e8f0b221b64686870f129501366938cc3036e01046818c5d07be0134208404b836e01046818113099e342420285b51986012c67f8c5d07be1044370804d8b1e1654686404b8b6a330c20280411a06044c2678d09097a06dc01f8cef096221fc02588ab009a0c042c18e8f19d216141738d0d19ee1c8c7f2404d808a157c2ae8ce71a0a04bc06a80771cf6086467b82e719d1012e25880030002012c02682e10fd603ea2dac4050082340c08984cf1a1206dc01f8cef1a4e0c1c18186db0dc233a467b841119fe135468685b3843e3b7226ac70f0b0a25e2208c3df07f110160208d030226133c68484bd007e33bc202842f085610a472e8d0d1a0a33fc674855d0b0a0c042568d0a8603000c025804d09ea0fc43f48806822706dc01f8cef0082340c6508d0d08223424180807300ea10a40898cff003e038c0fe8cc309aa12c44a5870f06e233da180c4111a120104681803f19de32846868301022604b40988cc319ee1cbc387894b0b6312bc6854301836e01046818021003e038c2068cc309aa165437083f919fe12c44a589430e1e161467b830119d116560db803f19de3f9467b870f129622d425882e719fe33a42ca83f889ab0104681803f19de16cc35086db18ba1b6481e8cff19d212c42c2894288230104681803f19de328468681b7026610b4089850d01c61b6c62e87250db2330c67f8cf71d1e0cee67482e70b0a22c20dbc03f19de01046818b9b173206dc09984cf085a143419d811300423fb42da840c867701141a0833b06661cac2d88c24836f342401f8cef0082340c5cd8b990822134c26a86bf067606dc44e81fd043e0874686872919ee1c3c48a489d8082340c5cc8b9b09aa3fb42698d09007e33bc2d890411e2e343444e870f19ee04c47dc489d92fe154c49944119a1200fc67780411a0610442d885b5208234344a9833d066607dc67e8efd19ee1c3c44e83c912fd254e5cc8b9b1fda045a208cd09007e33bc0208d0317362e645c28cff208a104472e8ca119d2167468685851286254c273897888230d0419d86bf07ce1042822d04719424114098872ea08f0d04199872ca08b044c650801f0e5e410e10e81fca08316c42da87289f7335347dc810e9a4f04b4693503f8362075a81ec1db1d1e08942dc503b85ba090c1c650398c92) (ReplayFast.packedGroup 6 0x20cc0e48efe937b06ec36e8eea937326e42e189bca26704f40d44c53a13e10ec6295131879e3a6a897c2cf02020d7418645b78cde16da896c6e71f3a2352895c037006a167a894c70109ad127e24f8e40a24f120c79651258906190c891c44508b944860a782411d493dce2bc8f729c8b139c25ac8d51c8a12d288fc66d07b544763848c20a1e31174878845ea2371bec36d82d118423a9287cc49121f11a76306869d06f5435629390d49d4b0b447525119884a06aa722c5bf07d6391288bc6f90b6d12de09184b6a22b199c42244a58e2212947f05113808e01242de51118c5a09a2870c65521c143de24990f6a21f1ba416484a695ff2bfc23c45a98caa171c37285a8a21b0e94713510b879a3c72880c2c9220144263248e4481bb037407b44bb805600bc25d51078b8e1b9438951058c92166a87cc57921f108fe16c823e9edf1b6c7b750398dc240e2881c3ab01423f8c40650d18aee4342880c6c70f82206c25382ed0e2a12bc62750ff892e1afa16dc2db0049235636388d48b771c1c2dd50d78d8e435a87ec3f908b143ee0a0851ea00f19347ba48d58dce2352629c0710bf918de23884568c1718dc0de85cb200e162434d8b448a331f5c28c860b16111a466298690a1f31bc45844611903218426a7c0a121f2353a85dc2d32175205633786ff0b71204639d8811102a2c2477a860d0705129e36384a6a1f30eac0d2810121c943de21f85189a9f19443118fcf206e2e6c0e78e5499cb33940cc8d4ea17708e485d50f58c3218b413650f3806a00c413250f188fe0fe2877c02102a943b607881549ecf1b847b34e658c863992875c07100d60aea874c2270575439e0e4826c99bb03ac58b4cc99992351c0cc8cdc9993060c0c38cc8a1cb02840ba4f1d87463c72871c06d00d60dc2870c5c70cf5166637085989f0b0f3c7c250078c66401a410c6330b963f84410867aa1bf2c5c08781010619437630990db8c42115a86cc22706e141e621983f89c7b1be42dc45998c92391471e85989e4f0f2c83c438f9e4e0e3a3fbc0570fee11e286bc6e709ce1c526f5c1390205101e0248407004920fe2388458903b207441f4c5398a6313c3bd4d599ab213146f550d589261462869c2951b420a72743ce87169a1382868c8570e72124c42550cf86e20c3a76fc6c71dbd38f60e68e3c8f930794190827d0f721f2278dc2391e35433616781c9047d432e2df867aa193090467050c79d3202b40428392a18b06ec8614151888a190c0a8423f847e07c40dc50c38c721b2c2c450c18c8a120c050883308ba0724762444b88920c04720851f093e112c0124449893a112428d50bf888a42f6050865108bd42ee0e481b8a1730b447534dbf890602847f184591b7e20ca72ac4851ca942de04e8eef10e140262e59009036d3fe632b8633036e172c7fc50879efe188c8434ef383ca3bcc2e1875c9ddb19c47e381f70b7e3bb2712ce2508123f1a85ac6d30b964272859c4971e313e9e3288fa690b71d6430c885aa00718ec36985cb213a400c7bc50b1873e08bc1508c810faa1ec4437486d90da3aca59ec489167942be37981e51de642aa856cff71dde3dda855c5c10eb9403e1658399201d30762e58c1ca13b0d3437487128bd71b642f54f5b8e863d6a0a8c74302a1022e314808a9e4b18d47924007817a001a181c41506050256102809485eb04dc17a4fe982463fa2610c743184121ee377887a83ab0eac0ea500d906a40327eec43b1fb91a5e303869690c3196c430502f8cae40ba1f7c42707dd4246091909092c301144b04e8f82463a3a5fac20517e941be09080f89f9708ac7e54f3b874a3cea754c6e51d51413e067909ca093089483744f9844a13e27bac3af1ee9401609e9048825b04b48274f91840a3e427f0c6332009217e09b8fe08cbf197c42f49ad81da26b280bc63f202d029605880a49f1f08847c74f9982623e6232ec6eb0cb9211e10d88469053089c41448518e062142805c2192015012e01d804a882310a42084f358dc23cd22d6c4290b5932be01a8cae90f70eec43d8ea2811703c40458154a10f0f3480c4f259e4a40ba780c2d5210d3bfe7628eff028e0e4a3c4c1250f1121ce050857b088a21cc22f862f029205341fa8f00a1530ec43ac50a79dea21bc3a650a58dee35b281cc5e707ed075637081d5106640e411e8239004a0b5407f8310a1471f741c045ff8bfe18147d550a18e0e16f284fc43b0a213c261138f08a13b088412d82c4a13710e434282290bf93a361968e8ca0e741cc1fc50998846030c3b85097886e1432837c43520dd3d660eb8f5903b1425636c8598a127032c73947e789fa136227cc59303b50ad606e812505690fbe095870f09f1000e01787e70356000c1f7509185ce03f2847c01707f142361128593211a091c0ec80231f6d423657b8053012d422e309862304cd32161148c84a113022c044862ea10f0b4c01250858c8618ba4b0c12f12c13ca63a18f28a1073a9c73e90818296051c7614b438856102a57cd08115f215245a150818a9e15145804fd78e7e19cc3b086ad0c5d0a6e0378fd685270a6c3118292a0ff19cc33789dea0fb072c0dc507b9e62117283cc2d71d3541060638e729dbf1bc42738ede9f7b046c7de4007a082119c0034b1782620cbc08748079dc6201c27b40f38b0a2c5a078c0f301e1)))) (q (q (ReplayFast.packedGroup 6 0xd3c363811307761ba4759860906460d44429811307761ba47598663078a06dc0e0861913222a2447288e113960c9c1598f1b08950c8e87d832286a31ba408983bb1d463aca1a7c11307761ba4759866314f90c9e1dd86e902263acc3318a8d13f60e6c8c94113864e044c36f81c10ead0c9e193811310ea38d40e083bb059a0d3c72983511a0e12543a3c6410eb112564ce900f14110d464cd900f14090d3e4c9900f13f90c9e089864f03821d62089c3bb0dd20b3443d86c310a6044c4c98f9f132e42cc2a88994822721ec36182cd0dd20eec43b87c7064e21e423e81c1092a044c1a88f9f11ce2a5c31c8531152a0d3c6df8a9a86a3044c36188750ed621e423e81c107760b341a88ab5152618e47908d070a522ae46df8ab286a30d44089c6c310ee206c1dd86e9059a1b843258113225616fc389834b0e8e21547cf88eb03a91d1e0e0874690ab1b84325912b11f207523a3ce970d7a3c6224ac87b23260e6c3618879104607041dd86e9059a228445289fd1f3e28043a084451e5a19441a8849508e221cc3a385290c46194c8b1880d2166120c14f867f10a921ee2a98a8c880b19143368404892b0eec1668b53091e146a1a8c4451e5a42fc21883f907c6146a193c03f007a0c9a1a7c3bb036e21dc40d887908fa1ba4166873b0aee1b147fc900912e23f841908b0901860d441a7841f092a03ea429c39d23252136310845e8d2f1b14166834d037a403c1cc8607a30a1f5a1c1c6c921390c8e1dd82cd0e760e0c429851b0fae181c42643218d8a40820f4c50d0c86120c21d843321b640b20e0c39703d2464c43d81c1134228320e0c39707760b343748b0b10361f1c3e08fab0d2e0d34364909d05da0bac1918321041607043c78fbc838306b40e0487b872e464c0f4887a93430eac4d051938dd21b0c2ff47a78a622a020f4c3bb0eb61c2c1ba831523260b841a6836b07ae379a0e0c7ab0f4e07a475481c0a3270ebc34b89fc90f708c443d8ea38cc62a3234bc697072e1b1c75186e9059a0eec34f8493157a12448c8d0b3155d1a5e1d78696a31f13ac8b14697872e1a5c1d88397130e08c443d866313f546362a68aa29d471ba42ffc2cd077617fc04e8ea322f9460e11b8296a1331864310868884bb15b484b856e84af095c12e862e9c5719ec33c90990e212d26241868e945315e47e1875c9443120c2b7485587760b3439b86e90d8e28845148b49069a124486b885710aa212c71586071d6528868c18a2084ff0a8413f518b8132111c22e42998c560a62510c55114411fe636387f886f31dac40783790e9945668ac8864a31308ec15d51879f3a42d2252c81b0d8e15dc252510f86d6443c807517f888a454628d86af0ec1443e88087d690e30d3439d910f0c0a18048a88870a2fb17fc4364f9f89263e7a751c8630c12392c75148618b8e079443044a5894a2c227fed17d0ea522ae3638ffc9023004c8bf4519859a1ce40a288110a3222aa7cfc52716a73e7c300860716a61d228b5c621052d443e39a86c7069a0e6c7fb90b710d21834887449fa2d621ca08bc1170a0e127a8c2c7c105d5460e1cd8696880f101c2de51018dd20d3488051818c6a1d228bfc05d0205429e2bb8f471e410f161e290a6896b139c36384b4a2fb1a9c28d4697869a0eec16686e30e762c2c34b910e9a0f341c0db50658d421d8a3f6c7ed20c945ee2bc85c722593c8e7918856a03b3ebc849845c9e4b3c9443b84a389462c22792c6571e4922ae4558382894b1b1c2e584a4895312a480e517984620e747ca8eef06f540762e5901d1fc107fe10f81fea2ef07942d45175869a37c27cfc73510962c2443a88691f3d20461dc82cd028a2042896c6c7092244b28b9c57d0be6327a8abccaf068d391631982a11ef21eb63d687d48ff3124472244b58ef61fe442a84b4904b06f47bc882505dd1efe1658231037a0e043df82ee9f570efc33282331f5544f61d491569deb1a9c78c4e2d891e3c62683c5cb0aee1b8c39b86c710f221dc23e881b094a2c2267cce4b103d21be0c38cf88fb71d04647913d1a0d1db60a285271c5a1f6c77a876d10de45ca88ac43f222945ce3a7860321a945c6311826aa2df07c41a14f9f9f3e1d221f4c3f507d145b636384f106a61c528b5c62310193cbe2e18f78901f203c3b58f2f21a945a61e6904ca2c7458c8599167954a45962a78a829f2b0e747ca5163a2c62aca424c39b1091458e2a48a82a2c30b2c7a38ff69ed7392c7b5515f877a42b216dc2d905b545663109158a2bb451473c8864a2b719043a9437f9dde0dfa17bc2f70d7d455e3ab86a70d52455a8acc4970a41455e0a7839322ab18b42905153806a00cc1885151a21e1f5a707cd391c3a12c470745ab83ca16aa34fc7370d3d1a7639d8e350d39429e3328eb2a037053c8184ffd8b963f84256871096a73ff44314b0b8fae2c2a34fc6970d3e2c2477a8b0b90ee406a34bc60d0d2d2bee58585530a962bea585cb530a922c2a424d0a71091453e67d81871b1d45366fe8df7096234ba8a5c6a709c1452626d84d90932102a8a3c21b05753b4639f86731da1451638087649f9301bc7e451438e7e19cc73a5141894e21a289fc64d07521d6289ecf1f1cc944ee67d81991ab91a7634e884aa2730eac89a513785a20e9489851358566420e11b880c9dd70eac168823b2106) (q (ReplayFast.packedGroup 6 0x2d7e6a78b5e9d6310b42064ea3855e084c10a87128b2f18fc2f29059168e165c3438ef90e553a5e84490ec9cf3034c16240838106055273ac43920c539962928f209c5b1b1c31a85271e462352578c20515e12b2e08a810f0df63fb2507c6d70ea526ee39284cb0d7d0c8e4dd8a63064644fc57446018a922a3a191c323134618f43618921123e26ec5318a0f157e389c300839710d20272507ca0f0a4e2a82507ca8f0646268c3618f5310d218042a48abe8c031cd4490891f1376298c38583151c4e44341cb8aa106d6440450743239242247c4dd8a63074e389c55f8a8f064614bc56543239242247c4dd8a63074e389c55f8a8f0e160c54550852706463cec1b586011be10c8e1d3823b101a0a7c3618921123e38b457183230cb23afa716c0a10ca23ea40a383a7047620344198221218244d40da8dbf87b63e024bdd0c312f63c821a7c643069d34ce06d87769a0f3ac481f85b8991b0e6c5074c558c763cba627c57b22e52d7e3a08e7496a71d047324b458c763de2585c43b1f951b163628ed6937b18ec7bc81bd168926ee08982b315411c5e3e0881b05d626f438b48ef90e21d4c7fe86a10c421d82438c6130c324542400c6af0a351f1630988648e9b21943108dc28d2f188428d4601869a283a2dbc64f2151146637f85b68953120c22e84591f9e110c835902c875b11143268ffc869f120c3464327886614320f4c483144215ac0d281e885670c9c8b1853905650c9e15984910d8e1ba4166873b064e180415985190a9e27ea193c2b30922146436386e90e160b3439d8315064e0d3486b885710960dac62a432785660d3c28c83270dd20b3439d84e7141a3b945028577095244b41d68a0885671464159869713fe0e6c4384697869e146415986c713fe0d345578ce31dca391c1cb83b1154e1a844ca860b0d2e2aac348c3b50ec518061a690d710ae1dac42586011fed0d3e28c82b30d8e044c37482cd0e762ac45078491069a435c42b876b109615dc3008ad51fee0d3c5744519864e14648b185290566401c34845198a320c9c15986e9059a0c543a683750f8a3c6435787f98ec239e43b247c58a4e1cec55187c50cd6120c81685bf225a15dc2bc8ab5202e2ada3e2c5270e7623d447c8aa31572139c8bd84a9156e2ad40ea899722f20ed477e474da00e146415982cd0e762abc78b8adb0af245ec8968ae1075b16fc1d645198566044c28c8375062a2ac41eb8117077204246af451982260c9c55f8527200e2ba2193c3270922124c1598e2d154512d60518d08875b19ac8164351850e451a193c51905661c2c19384df191a0c9c8b186c706a214641d686e90e760b3485382b3161221a47a9853909690c9e36383510a320eb4374873b059a429c19382b30e9a21a47a987490f8a12d4300866b225a16fc816474d8d8e1ba439d82cd19322c2228cc6c70dd20b341a882b309ce326439d90a7161221a43a68f53073612d655388ef11e227fc0ea899486a3146425a832706a219ac159870b0ff215dc2bc8c8d15a62b6c26f863f0bae40aa3fcc2b30a322abc19383510cd60b3439d912d0ff216fc81691628ff30acc28c86918a722aba28cc32706a2131e8ad86a11ad912d61a882b309ce1c2c18a8aaf0c823dd41b5917513fd0d4636384b50a321cec1668ae106a245ec56d8c99064e1bfc36386e9059a1cec425912d100216fc2db83fb0212131a28cc6e9059a1cec7728c991096215c8038690896b139c1a8c2b30d8e1ba4166873b15562abc7728c99154e212c42b90b5200e27fa193c11305660c9c2488ab0864f26ec08982b3064e1fe416683510c861b1c374873b15d2429c1d68ad5141e14643708f95096a21a24ddc11305662ac23fcc4e715610d4636386e90e160c548038ab106d6283c2738350896b1fec40d87f8864f044c39d82cd0dd21b1c57182b31562139c248832715aa12d457487c519323d1a25ac11305662ac424886e90e160b3439d83150dba191c25a8f7506d6283c1a68c4e90a7214c79049a18c8e44aa4cec067006a00cc03283710611127e8798741093d25c62eb859a90e712b4699434f9ca60ee41a748538b86214a159d0b305650d3e1cb834e90ab0f4c3b444a98d8e12a419348539da6388224ac53d15010ace24a82b28f8b1d243a68f530c6a0e6c487890d159e28240ea899c8d3b28244df82a1130d1a463748715069a28241908a04892b1c041ba83151cc20f4c3b243ad8dd20d341cd8f930e290ace08982b3157e044c1d684930d8e1ba424a4519923e248456a8a0f03aa268a24ac3b90a310f161668b5e875b149c5744351869a1a42193c5771f3a0c82159c6c702261ba438582cd0e760c5415986411eea3b943ac839707622afc50789a306d62b54249834d18aa06f43e242b387721b1c37482cd05660d3c1d684930d3a215c193434f82261c2c39d831507620ebc507910f13450c9e36381130dd2394c1a7834d064d0ace1cb82b306a20eb60898abe86a30e5c72986c702261ba4166834f069a0e6419390d113750d3e8038a0e864f1c4c191cad50b962b8a159ce530d8e044c37482cd0e760eb456a8abf141e2b8c2bb8493230d070626c842b2291044e15981c10e8e0eec37481131d66198c0db8a8885670eec3748113078a06dc166834f0d8e0acc1a8919310a60e6c7cf899713a22ae489c8a008567) (ReplayFast.packedGroup 6 0xe948638ab90b9634340518a8084e71a8475b8d6d04e601543e781eb0c6d09ce76c814300aa1f3c75b863706f21b0435386a5155609cc78c8aa31dbe078c4318aa90a1619bc532427394622aac4ca86e91665095612a8a3a83d707ac52941439d6e1a846b6814300aa1f3c75b86370d4209cc4f48a451d960acc536427393ae3adc3508ecb22b909561598a5c83d70acc51841af949a0acc53c414380aa1f3c75b86370dbe1a840a189db1d96067e53082b31479050e0a18eb70d4e1a8460e86730ec1050e36083790c6618dc2e587cf1dbe21ac23e85891046149c39a857705c2050c32c843f1d7e19e44228249041a11dc15581ae82873adc35086370f9e0de476f88690a4e124c02a86c10ec2206c39a867320fe271c7b98f47062e3aa202ac2550b9a3adc77783d110a61a9c2a48c1d00aa3c64551405580aa3adc80a86a71e322ae202ac63706f2172c3338639076a015413f82a11d71015631b87cf076a3adc1e68667014610741bc85cb0c721cd418a82e10d8201540a1819f11c609cc33d88431032206c2c4871b041e07aa139c03f0b96199c31c87350aee0a8c152827303d6430c40f881908fa204c421885d087a19e438d8dc308e639dc4798e94833f18dc1bc85cb0cce1f3c2bb84ad1fc2208440f881904e6210c40984650cf1050e3e78637076a3adc1e683d1083a0c541bc86e105c21a9c35087b90fb21ff442e886b0d56050c27184ad09b644a4410833d065e104415182a519da370458680ab018e360a0a1c3790c6e172c31c87350d820c8438d86990d36050c2e782a3103e1ecc14041438f9e0de42bb82e10d821a9c1aa87cb0fbe0e841198bc302860a0c0a08fe90f6a390425c836d132e0fac21e90bc80ab1f3c31b8667014610741bc85cb1d6e0b8436086a700aa013c2788b5f0f721e6442e83210e361b94586811f033e05047208f17156d2d7e27880550b96199c31c87350aee238c0f590c3103e206442186790cf609cc232881283d706b40f58f9091c7172c33385770dca0c847168a7710ba09cc411884508c619e220ec63706f2172c31c87cf05c21b047908f751d7e21ac43482a508fa1fec40d85871fc2162401787b911c613c420e869906411ee63dc86a7050608cc578cf1914a9238e01f8af084ab173475b8eef07a229fc31b83150f9e0de417086c10d4e2d7c2e588e31396196c78c8a810926149c76f886b10d211f441187fb1036107412a4c1d9e3227425afceb7202a2a222e6c6df151a15245af458787da17342c348538a7a0de431b87cf183a214c75b8f9f0cde2a1a7cfc86514fd3b6e3358eda983b14f460e4eef9d6e1a843b24ead8ca23ab23e7cef51526152453e44b79dde1aaa0d7c20d049206bc0df42558c7219ec33c80c3218608342c383ed005a06ac3fa847909d6095438d441d89e212dc38d42558c7219ec33c80c3218608342c3841d0f9e0952429c6e50a52214a7cec64309063e4e22284569e572afc2978a8e9d6f3bd47958601157d299685c8a651d6d3de62a78a8e966718e42e5865b1eea0a845994f758b96196c1508ebe9e571a9c78c8ee18aa6152c5404edf8a4e3c8276cc6df155d38b62e18ed884ab173c1aa425384aa02ec12945cf8b9e083c8614e2b89063c5260ec6df15192d7e8c88abc964b053c8aa8ea4961b049c0d18ee106a90a9e15482a70fa129be36f86a71e562af22ffc39d0bfd29960a0843d21a929261199114936b14942938b24931b01bc03981a88f2b036c08d87948c6f1b6c31b8a8a919b08c41ce90b68c6f1b6c2a486a70c6d20b67c48efa8c6f3c6455d43798db61b8456883790dc22a5a220c6510c6d0de61bc86e108810de67ce8f1706f1203e31a89b486ff0dfc7ca47ed8a4e203a1bcc6e106f2110635384410a8e2a121bcc3791f3918de6a78eea88833c6455a41e38cc21b942bc852709261cd431a85c71e8e3d4c3a48ebf1c5a00fc0f184f110d621a41398ef11046445442287fb1036169c33c844109761fb4715437986f2307437086c10d4e2b343728661119a184c310866b159e2a142e38edf154e18dc89484e31ea6149c6e18ab48c6f18d41fd84110b4e20b442186370cf12336350876086f31b841bc89d48d2f1a9c35086970ec10de6466884f06f23e72466c8cd06f21b844c68f631491263635086730ed123361bc86e1119a263437083d115a926367ba8a58919b0f3c56a43799ef2458c3708f93119a0de4890854b15690de61da86e10d4e2b34766887506f226342a38a6486f31dac1da86e3183a1b0453783791f3d29be60e8f950dc21a94482899b16be2ad2466cf931ef2458c7d488cd0a961b843538f63131b3c6453748cd8dc2152c58686e1156a307443a876b1f2a0acc37086a51f7a23345af898c9f7b1a843548349183a21d43b58f950dc21a944cd8b5f87562d7a586c6e31d9a3acc3318b0c86f3149c1bc4fa99f263d8c37083c114b13e4e37089d49ef33de47c98f9d8dc22b527c9c6e10a762a127bcc6e113aa213c37089d5146e0acc89b8a589eeb0acc51b4f538dca18d42e390269e8f18d42d490230e913cbe21b8306983b1b8436f8ad294ef18cc2e58b32949329241598a76966719ec4108843095a206c1904b2f9576172c55a4b2996522ccc2e18b2e92d730744b54f2395362a5c2e58a9c9df33c6451948ab8dc622aa76bc1851a15))) (q (q (ReplayFast.packedGroup 6 0x201c5c94b0598ee320c1ff8806842322c45828c83182204a40168210960b19dc5c3846918692c0e2bd857d16062c142e08b0692a718546398beb12a6187443f806f0d0e0b1260ec041007e308a5f9c52d159126264c48c7a97d701d443f4b8f8c4a15ec2c08f1503b108461088536916303045c7478798e622c443f431f97e62fa40df8beb035a036403f80c517421ae435d8bb901ea0c7c0b08fb317e21e1c74a49538c4a3c520eec1dd12a5292e1158e8492a7254c6394a2b826a06a24a9c87f173222c67d78a2a83bb31cc30e86250d7615ec30a857d0b0215fc35281dd0b5a292c43f906b14ca01d42188c1d18fe43c48168c0d19123c540b381d9062225e44588b5912a531fe639898d10fd3076643846918f92f760669132978f14ec57d4a4b8afa16b45fb8469178d0776639857d03ba292c2d68bf6949731cc6768c73149630740ac819317b9077663981dd18fd32260b18c1c98ff33b46444be1823634ca5ebc12f03512f36356857b0afa1a9424185690be63b043964b9f8af615f45cf4bc799da2fe25cfc6851c6527de1998c7e83bb27dc5fe89f703b9262664784c3179d07762388c1d0c4a189c35d857b0b021a940ac8a7702ce058c1c98c6117623c547d2857b0b0207744c48c1493ef18942388417016e00ec63986150326300460e815902c62e7c8c58f15178e21fa4c4c2e913ee28541ce8988978f00dc2bd85810afe018403a8435086600940ec8be517c203645eb8125095e08443bb4a4b8afa16b24a5cc9f1496322242bc857097e13045e3485798f213145e64835825e3e0a040c04501d602023e6c46b08de31da3cec6ad0d72011402484dc8dd3189430a816308bd143e0218f5489ef04e421b850e881b15ec2be894a86b3038c76143558afa15fc20641c389ea463c27b40818b0215fc0188080837f086c144883481bf215c38840018f3a1f343cd8e630efa048c015820f05ce424407b835906aa000400480e101be1ba436381ab037e070c3bd863b103e161a754c07901213a5617480f69d0f15f42bf8b429cef04f477d40a7851a029a734c2511f213916104831d03cd390e55a81bd132d38de05980bf170d36ce6d9817702f22dea716c043008e0a7270bc67b1d7a10226e7c57d0b02086c0fe4db39772062c5c04d8380e601d41b84ba5974a2eca526ca4d15c532366468bf699f333e42138425190533e67cd8c9099db10c443f4c8d97d6168c5ff4c2d985a327a63fc57d0b02410a637cc6f0b0a303a616cc2d0b4631fa60ccc9f18e6161460c4c7192862ffa621c27f15cd29e653c8c3a908f189c35d88469867324c2af8c0098572d1467c900e919b08ac4664c1d8c4a185422e4c0795d22f0e6468a6296bf09dc5f54b3d88761732599c20f0426301a592c56920012bc635686a50e59258e1cf8962908f42041c943458d5a1aec2be8581068a211c7d6494392862fa22e7c6250c2a173a180c5810afe0c0256bc6150d4a1d4a403c129100d29e65d384b1186529de30a86a502ce1d52537c6250c2a115a2fbc57b0afa01bc03685f686030c046324a65886621fa526c9dd0542268a525c677188529162bd858104b21f0e11081d885d70b2c3698231037a1f543e182ea947330542c28c709457189430a843108b927a6002906e938f03ac61549318d5a15ec2be86a50be6087c396843b0bed24be77388e9886e1232471c22f1c89233621c85cc90a7186c3118688908701548a98eba9043034c8744819886e2cf42884813886e3c2a3efc4090b963e8443447cf93a20a844cb47cb9b32158470c47b99bb636cc1268cba8ac7158c70b47b385b6390a2f8c5ef0be201da3cccd0508de38423a6c6c31ea51d2e38084970db51b8633786ff22251b7e2ee91168db7011402484e08d3f24c449780248d330b241a684a68d2b1ac4743466794ba2a242a78f611555199647488eb00ed18260718f5087ab012483842818c5a186c1ea427b8502182413d427d8cc209f2329c6650b111036215840c8c6f1244376869e8c0f18f446641f58cde07d485045cf8132117a2e6c57d0af617e22c4c74b0b121a5471b45899d661a4c3a543bb877640ba204c63501390f962de85b907ca102213ec3b7078a0794515827c89e30b2c7bb839b0d9e181a25cc22503b111ce02a8311061a088c79e44659aba05fc67d43799d960af2124c24910890206040802486db1d0487f432380aa00d4019830e84ff0c8c51f41e380aa019c01a803300ca433a02ac1e30a8a0152139c5231c39078e77a8a810a9e01520a1c53d22c5015613f80550f9e18dc36f819f06da09fc1398eb7202a050c02a87cf0c6e1b04353825506f20acc52d81e315e10de631b87cf00aa09fc1398eb7202a09541b681430d821a9c51c81e31df10db678b8eb684ff3adc13990150d4e09fc5448549164a2ae213fc27f0b9a1b041bc86371e4221ac23e81430d4e172c32d8f751d7e430c14f81bb1e320db420ec9970a9226421b6c23b074639a2155c5cb0b862b5a141c549151909fe1398eb7028601543e7863706f21b8436d86df0d4209fc141901504e21d8478b87650c26194c2f982ab0b9614546c0836d070a3a6453b8d0d053e30bc13b8f1b0402373a1b6c6e50dd2292a155c54916210a0e537827f8f9e149c75b82730e9a1b841398eb7202a1b6c78b85f3028609c431b83790d52) (ReplayFast.packedGroup 6 0x21a400589130d861b8c39b803711720bb63e0834d0592129c17684b11895078637188c1128a22a42dc834d0592078438a832509c6041426084db12711a6625188691036198c48986c300161b8c2df871306ee259c450865d86ee244c01a803703c6197432487bc8cbb250446582b311b5128e33188390c7a244c36188b286330ddc33188390c7a002c48986c30dc61cdc01980350af20c6443c887710ea3bc440d876b19021d2404e839712061a6432e87130e220d2c184889f11520c5c25143198cc620e431e89130d860c64459c09d072e184433188391902228218cc00b0cc6244c1bb88390dc61cdc43483190d32240a18cc869103621ac778800b0cc6244c76683770d861b8c389865d063222e234cc579006a00dc2df85c70b36167431f805511a22524459839f0d3123d631f859a9073220c59d890d046e002c33189130d8600c401a80370cae18d4328826917360a7c1cb840910d6208c33d85bf0b96166c48146639236198c28788828cc7246c4d088f50c9a002c49589130dc62674369863b0aee00c401b895d04620b2c22f843d0e6e0194031806700d2199447084930cc620e24aec92b122626744ae806700ca0b841b981bd00c601a433288d712ea3c9c28b88b9200624324aec95d11ad26863268031006e38e24ced007114125d60328033006a01a4288918f1a4236ac1728da692df078c46b4967869a22e23c9c03d0f25078e16881e292bb0ea448d49538aee2c4a49bc18f19891846308899c8017002c738891e92671b64799400b923e002c493891311ae213c15988b8925722b4481492780d2019403380630cc9002e48f892700ce019433983cf0482018c00580691dfa396c86948878c7218f444349278ce63dfa48ac3a317911eb65a283990f590d161a2807706ef2df41bb48b18e120154167836c915b1b744d0450f8762143a327c3c105960e6c8be461180aa0b3c8a9450f846e193c5cd4377909e247a1a2c84f06ee24dc427837706890a7602380430c5a188414e437786ee13762a8855312490dde02480450e12138424b854b0aa6249a1a2c049008a15242a7896712ba1c24750431f93ba03ce1e089c881333c5c20740518c222d12027c07f03ba1ae435d857b0b021a9443f804f1772058c0ac8167179e2e7407a8bc50966143c5bd80b500a22f045e88f8f1776399c2c28b7280a3013c05b80b51796201c5e0404f90fe013c03f81631801013e43f807f03ba013c0ac816117422ff4259805117da02d47d78b8080a301fc5f88ba110fe07741f586bb0af616043528f8f00a22fa4188831f1701013e43f807f0d721aec07a850f11621ae435d80f5013221fc018804f015e18942bd85810d4a059c53b852101e602dc05a89150ad210dc1bb8f8f100e0d1473384dd03162f8a26ec1dd07d615f458e85cf1d8601245d2804903ba036c2598fe7115a316c1748c0e86ef062c5ec40f38a1e063c5bf409990fe00c40ee86b90d7615ec2c0857f0d4a0ddc7c7805109ba03d449581671cce03cc5c98b7917122e0c25882e9115a026401240f38d7621fc1bb805109ba24ac0b386a50b0215ec7c78e6703ba02dc48a880701e632445d78c1318be323c2c282e9116924560c58bde81e7160443f857b1f1e07741088355100e24545d88ba3144a2ecc25680f2922b07741f5857b0962245463e8c5b181e31bc5b9491581b62452495c07f116336cc5ea44dd8b0215ec7c781dd07d61a9403f86bb02b205845fd8ba117d22e045f8831109620c7e17480b714322fe44038c7080a3160443f857b1f1e01fc0278051015e1ae435d850f01ea056476a828d063d0dde03f837717da2fec5d080c301b62fe4743891517ed0dde43f86250d721aec0ac8a770a4203d428784dd11622e4c2618376916312f405b80b5187230ec1aa84c31869137602984dd06ee02dc05a8c39042222c21bbcb8717160ddc5c244dd8d72014c35683fb09ba22c405a8b7901b624545c9450f806216042bf850e922b013c0ee84b11fcd22c60ee83eb18762e9c53c8c3d01b61e2458c85251629084635686b90422137243fc1dd07d62096312861508bd0dde1aa8211885624520dfc4370a1101fe05c80b300fe2cac5b081bf16c6424c0bb8b64837f02e403f82111656201c5ba80b316c206fc5b48e8716e2168c4128043138e0dda412c1dd0af615f401a88b112e90dde03f80b9042202cc5b081bf16d22cac4038b751d0e2dc42d186270d7615f45b2887f16da0e4c52d8377104a2dba458c58516cd21fe03f80b9042202cc5b081bf16d22cac4038b751d0e2dc42d181dd0af615f45228b670b0a2b32412c28d1c9101fe059807f17310d160238dcf1e120d1203fc07f1b420842403c439173d10061ee8400842308447d78e368f9b2bdc3be89e901251e1e20b8ee28d17106c77141dd98e629940ee45c58af616045138f8f125516d660e89f71265159633a82c488d31874313857d0b0208740fd81fd1cf60cb406b8f0686b301141ac440d8da620920eecc730af615fc8358c7319da0772108c0bf01722daa0eec1dd034215cc0ee8787116231cc5f58b8f19f215944a98211172e324460b8c3f007604a4016820d0a6d084630e861512a61a2c6398beb171e1e1c0ee88b119f215942bd857d081a16d443f8429160608445ae8b5b12de171458284690f9a2e2a234c46907fe)) (q (ReplayFast.packedGroup 6 0x1a9435386a105e917fe02a86c48bfb015486f449f8c92127a254c64309511786366876c8bbf1b2430545dd8de63bca2dcc0551ccd167e36989bc8b3b1b4c3df459b8d9e21222cbc3ab1a9d022e312808a860700bc1814591801610ec11487a08b0f036c07b44b780aa1642199c3331d9d128e0608786880b10146c8819d19cd10160c4818719f90fc629f853d151d0dee3b58e3505963fdc302837a87bb359c685817f1b310f166b3818b1a150ede0bc8cce873f05dc6b3438387061494291894c870724f4294896486ef12cc06d811b1fcd0dc602e805b03510dbe005866d1cba1be42ee8405207e32bc02a8596868b0ce435f430f80aa0c3a191c9b703510c86197836a8627031c72f42c788be117421880cb09190a062f08b8c8007107c2568002810b306c05580a9091a0214336908484fb002c73a426d996632fc3878cbc847b0f7420a83f0846f00a4058877083c704e4081805510be10cc28690690e3e41cc1f182f483671dfc83a409d86c23e8a04ac2510129026e328823d013609a2033c32f06263e5c02a8aca80cb099413581b303b5018e0058e551e29016600580771e1208a439540378016035c6428f090e5500d631f85e5212900ce0058045129d00c636685271d164352007c5df0d0d0036309862304d9002e007800d0016222c46b803106460b1c1678035076e22e2018c00f11ae00c434d85fd006900c61a58033001a18441cb89130b0e00c436580370fbe243201bcb7d123e019c032803306e21c0c6b64035806600343088397001e235c005888b0466161c01884b706f500ce018800f001a2df40058981006e016448f888b11721bdc16683b700660d2c85789070cde2152019c0370016222c00689811172161c0188033006a0c241cb84b7078901660068981001e2df4005891f121a0f4c4174037801e235a018c00f11ae003401b80311e6a240a018c00d006a00dc01887bd120500c644180310b0e0e7402c8587073a078c2c3800d00aa240c489863f0d86243404e865b05420ddc4354059801a26040078055006a00dc481859d0c7e176413e890c8063161c0068035006e18c43de8886801f0164006c4a3123600c4441800b1116228400685bf0642003c8588902801b003448681e31142128c32d891b0d9e18d40188883073e0a8470b40318016018c033800d058600c401a8651050209a2034cda51a520ba46e940278c6a0edc856400f921a00364508b7d123e019c032802706e6002c031800d001e00d401b80690b0e1cd4367888b12260dbc2df8345120618fc11b859f0cca07ec48386a10d520e0c45c8347202a04421c1c6e5006600dc164834d145207946e084ab1a490d1648985ff11ae0dbc2df8851068a22e43558ed307050dbe1b7865311ad0dbe2dc89030cba19ac005800f00ce0dbc48387751efe07e21b7c00b1116003c03385a103f6166c1b7465d8016222c00780670dfe1c0c0fd890706df22e41a6836e8ca716e448185ff8c72002c44590ad0bfb002c1de888a8b7300d401b88f48b371c0c1e687328b0f128c48d40278946009a1b7c1e510090d161b783448a77374c65882511b4909f6005888b11060a8413e44a3894623f429e88e084fb002c445890711ae22e4119827c8a2f1b4c7b4450f837a36da251cec90945129e19886bf05e22d02252c6410cd61a22251c00b111622b448190071142002c2db888f115a220c0de8517122600d40338069121a17f415085cb1b450dde4118035006e44ac2ce863121950dbe019803505c60b946914345806600d46d482e91a590c9636b8754864300d401b910485db0efc17643198cd21b7a176c2330ca50a9e1ce8588846f18fc01a803712e1078e005888a80b301545a840278c860162005c2ed004e0a9c0f18915167608dc4c08927001622e448688d712360eec7558319006200d42048397206d078e01382a71302249c005888311720c64176891b03c61bbc2ff43198da21b3448188ad12350bbe32b867a854f009c01a803711420a9c17789030db219242cf42ef85de246c176c64d05d90bbe44181bd0aee249c005806500c6019c034839f0d5621ac434886308fa1f0471882ef068a22e2177c6d50e6e1bbc164877b09560bba176ca0f004d0a9e013800b0062003c01a82371676243417689030ca23e9c1348397053e0a9c3198657006200dc355886b104620fc33f42ed806a00dc49942a78a1e246a0f1cbd311ad078601e8be0804f249c032806300ce01a41a281e10cc620e431e800b12261b0c3718271004e0bb443e81e3116e0e747ca886b10d211f43d7881b0b0e0c6419288d10cae172c45583210e263afc09582a6864b00dc45e85470a7623147ce91628633161c40d82310dc61cdc16581bd0faa45b425282531d45078e17681e11072002c33189130482078c44f8c8110d611f462a8b45119e172c2be867111a22d4c462854711790bb60058913022625bc331891300161b8c0f085770e6e20e44508c81073e0d34164914083c320e4005866312261b0c371873700ca00dc0338377094621a440d865d06de07844a088cb115e0d341cf82ed0e29078632e84a310d2206c3e3831906ee002c33189130d8600d401b86990b3a166c35086a70c26078445084a310d2206c1bb800b0cc6244c36186e3064a259c38a43258cc620e41cf837700ce019432e836f0946) (ReplayFast.packedGroup 6 0x14a42918abc9683060c6a0444794ca29ba00ec459003a111c83d419f833e2a7a07ac6bb0d7203d259dc7d506192cc637386e515512cae030805d0a112c6614382c2925700f44954b0580ea2c1258ac041007a352a589c06f00d61432583c43b0bf62c16038850c9607232c6a14ad99f923e242864ad388922892566ce4d22652606474845a92cb23a422c494580ea3f6a425c61322e1037e364884b01bd1c6e4b28980885b10b420747198ca21172349c7190d261c6a043c0870159014602889d4923725144cf48f5a08e246a1dcc3b911e929e63398e9c94b71864888447593f611d450146338c6a18cc5694a4993962916150899093372a9c5428541156925a60b6825f02dd06d600d8968809b01340da899a9257010449549819302344408f8d1a85530aa45988ad09453448c74b4a25803a43ba503c0cb11d125a600f815481eb03d43b842a98b9625a2152c2a9054a260a4e3c03d138d27a666a817f1a7d277e2378de892cb04844b2499b8b021afa125c24b13351e1650385c1140908de0a58024814b08dc3c280a4938f00fc01d8cc6937f011c10d8076937b031c5eb49bb99e235cc0c58d5493433e0c6b9499d9b0e33c40bf8d54930f361c0bb8d548e271c4c67e8d9102fe357a4b0c0bd01623412060c0c112c1260609181210236351a4baccbb1d5234124b8c9711c36106c7084971884a105c70a493781aa19d449b495d92ba336c0588cac92df1454295493991e624e2459c6fd1165259e682817f1ac92596093811d1a2525860598d048ac73f443e585631b29257605c80b31949254e0d281a700ed253e31a86c31c2d25266b9818f1aa920c64e885491395185e30b8830928b0a844ec4941911a0a84442493d9afa36540bb8d649273330468b817f1a1d17462e885c915b1244e0238912926f10dc2b4848c83c332ac0f08cb89267093404b492b80763332493c0b50176328a085c0db0215247e0c38d0c83c3106c0f0491ba08a055248cc99b0542275248acd6902fe3432489c7d5004a06c418849118b02185435d8f59061d1a2e020868a921b266415089d2921704f483343459a4e01541a249078ab234e2481cdc5040e3742480c217223123f610d81f890870b5c42148fb85be1a5247ac3c313910d16265834491e705f4476c8ed032624da476ccd3033234f2473c46b08ce340a470c20f0426369246fcd670966358239bcce919ee22a467d453b8a76316439b48db998634640c58d1486330c6452d48d78ada15ac468c13b01aa09f2153c231054d0bde02a82f6902718b43119150885f010c409428b809210bc525425783620a2c0238593195e1e1c12b48cf8e6a4582465c1050ede05dc0bf8cd6918b164c809421f808e087c03b48c18aaa1a6a45ec65b0cb219544ef48b99ae635f433b8d808f4f186c3098e2c8d371a6c3d348b780ea01c428442918522306c31745a184e216840f28f4119de3a6405680ab1ae2006403580c7021e36140bb8d52916701541af872a86d301ac1b448af859e0d7c18745ab8cc216aa31bc6d5059618da456c22504560c3a455c2cb12a522a612582e3130d228611c907c8e730f8c1fc4265844e088c132443f8c8219ac34343b1805202ec771437b87360dea028c9cb00a227741d8854713a10ec602889dd139642cc2a689ce80a323bc4e885cb0c661ce44e5843f0cb2401c4df8ce30aee44fc1d889c9130608c4028489f8af61b6435f464b8c964252449c2cf0615223e09c90668df3088418545d98df21764445c6d90e55220e293843f006243dc30290a290fb184c3b047fd8a923c5c54347fb82561f422d7c5af1cb90fde06b833b07ee1232365c58b11f61b2c479852f11bd1b2e36590b311d91b2e47d853511bd162e43e89111106239c36685270d961ff43fd847d10d2162c480888b11da150446f488b91164604485488b8df613f45a3458b805a00bc31c858a8fff1bdc39644bb8d9a149c25d87ff2301221e1118368910723cc85988ed0a9e237a43ec9191d92244242ac0e71bd521461648f4c8d97149c25dc4930975162e365858a80cf04c4033446997ea0ba43d2878d0b0d002e005846886b3002c1ac48138016204a424c00b2101211e00588468603002c1804819801620622f8c00b0be10f5600583d48f67002c3d9444180161102203c00b080d0b6e00582da9087002c88e483f8016446a41cc00b1dd516660058598900b002c72a444b8016112a0a8c00b02a11fb600589608fbf002c77f41d5801607523eac00b1e011f360058f088f8f002c71347bf801632122f5c00b0bd51ef60058f5a8f5f002c60f47ad801630821b1c00b06c51e8600588928bab002c2ea478780163b123b8c00b1d851db60058e7a8eb7002c72b40258016009203bc00b00ed1d26241856a8e6f32d41268dac8e6719ac88f41fb8ce619bc0fd4715801610dc77b47139c7e065c0c28d508dbf1bec4dd44a38082128a1b7c36f20150c8e09d83228da702e43e646c585a2210a34ac6bd0d291aae39c8a48881b18ec20640f3879203ca351c2310f590bae1cc82ea8d371d6c5e3469988722f321f2c62107c919fe3618f468cf71b343f6459d87321672332c0551cd5161e08d858688031054200466380aa44ba32ec0551e71194e02a8f288c6301547f2461180aa3fea185c05506150c4602a8310861b0154186460b8d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40968e6f0c3a188431186131ce21bdc09c873f0cea06ec1378e9901ca057c135810300aa0afc21b8b7f109a12140f1872b043e0bd40a780bf0a350bd64188b8513390afe034812d027215bc284843b122909be0dd8069025a39bc30e86210c261bdc09c873f0cea147c0b8845d109a192421b848504de0afc390821f10aa0be41d282db868e1fe215fcb0310be37ac01083f8837739bc33a890a817f2d4c3fc409996b605f445c406980d204cc04c9097013201a40998f430e061d8419390dc813301a409981bb0e7e19d437b8e6f022240f4309861d004203bc0768fed141e227c02a907921ba222c7a1916916cd01a60dd809900d219d405f82bf0add02fe05f81bb013219d44a282f4857f113c22a80a1057a393c1428fd6854b061c0c18cd0817f06ec04c80bf02c219d473786231ce2413c41982bc817f06ec04c80bf086e19d4183829b8a0a39c406782bd0586097c113891e817f06ec7388099019e01a433a856f116e028415f4099854a06ec04c806905363c5c33a842d1f5e23a4495899d160e114c2aa888310ce2e045c38215005e219c05f8b8a854b06ec04c80691e2e19d42b78fdd1f5e245204cc06903763c5c33a8faf085a026421b80d1091a14144ce867501a2114c050848d1f5e39c41528941100a080c18182db0f9e15242a28a7e86070edc49c88f311da1f4c0908b4109660c0a16dce6f0c4239c47ab86f70d2e0b6a04ccf17085a06ec7d780690ede24540b087270ade33243c289670f3244ec23a8a8305ca241a034c1bb0cea028403482bd1cf239c458240698376033409e80a1226615a40ac8f170cea01a45858b5d1f5e0264582850d20da10cc0d5c70321ba1d8204ccf170cea2c2c45c85030eda39c478b842d125600ac2aa89710fd61fd404c811b0ba2080c3d0894116d624b204cc19319a101a60dd80cd226615a42aa81591e2e19d446d81bb019a059c0ac80a1226615a438586f71ce239bc281858b01323ebc86e8785129224f44738555118a01a43d08203114e105c0d5873719e1229e6f68df91bb222a46d84069928201a445349499256140c2aa8b5d0e5625c45b887eb0db217441fc820316f91e664738798923f1bdc7388e6f0a0628a431189bf0d520d1c1c987f891b72c1c0dd8faf1e2e10b45ae87eb1292236c33b82131be5236e015892b12e22dc42e887ea911710dc2b48fd48feb239c3f545d191ce1fdc23cc0b7018633c20d5c8e7016e236c015892b11b611e43fa8b7103550a6e14d80d10add06ee0dd85d102663d0c38187610a1a10cc42645d18ba2247c33a81bb1e2e2c1c26f8b0516262b642b782c51ad6213c72782850ca21fe41468fd70d4211348848f170552220a2e8c91f0cea06ec78b8b07130210b412e81190ade12140b68e731256249c2aa8f17111626744418867042a174429b49818376137a48fc1bb117b04f48028b7a911700ac0148ca89107247c67248679aa20664673467d99e206746ea42918522219a0ddc73f0dee39bc311861d0376015433e8e890ff2194c168839301e221341f1814f09411fae6b281991a091e16744865d0c6718cc7ab467d8dee39bc30e81bb0e7e213433e86c186be0bdc457467d9eae06ec1d286339ce20f4a17bc2f707c613c20ddc1bb0cea39bc4858e71057a439433a8e6f109a10cc0dd8e711f12142476482bd053e0fac48586211e2e22f437b8397074e3c5423880d702da28a40a086c10db21a5c5c6863313361e143f5867c8f0b1e142e082cb15322a1c55b888315b513c683c8fb7111506ee73781bb0cea242c0ba41bb9cde213433a8e6f1216188431186131eae0ed473886f712ba2dfc507850502da0e141d9826903762b4c8788fb70db20744395806306962364452888d09e224724aecfcf1cdd249e493895c921718843098b8f1c9a242c4c04b8f8ad23f3a5c6ca4f14a6150452a4b8b8a6e2e26090811d1a292e1e210841b1c150b6e0a6814f0a36127416d83d296cb060c6a24a298a0a140c5b2488f886e1162324c88f1c9a2592232c4651b1d163e22c86490b1e28a20c0cd550302375248acb5b122a267433b8966970b0a8420e4b83870a1c4a059c0b30172329a5bfce4d11d10e1e1c38b7e970333fc0bf8d6096ff0bc41d944a7894e1caa4b3c9671b290bd606780a1058909be392826f05ea2154250836516fb005c3d0485f8db2192484a80e710be1caa5bdc32708b12de6090853694f33bf44278a7896eb11643268ee508ba110c1fc4b73953e14945494b718236048c6ad4b6f9c821164891849d08663cc25b5cb6b1bc12d7e5af8b80924f02fc4934b6796ce05ba5b6cd691aaa19dc6b24b6b9b7a168c6ec4b698cee38225b3c16d01420eca426c61310992d9602c805f058524f66828d7d031635921e2c3c51afd0d8e5ad88b902ee24f41b186771ad12d865b08d6f1aa206346c84b63996232fc33b8cba96c32d846bc81811a892d860bd8f0296bb34a469d86771a6905e60bc8cfc875f2b5c1d74b0380aa0bf439549e993d238621d7c6d7075e21524f4cddf0cee387a3e9c7d313d205e40bb8cca930f377c69484b31bad232e7d7876f91da1dbc66c817f1a8920ee35f872b05e220ea3b7c17902ee33421cfc39f1b310d8e4c38d7285b70d8c16d872b043e0d1a1cfc39f1afd0ede58188cb076e1dba5adcd9b1b0d2d4e35e834696a3) (q (ReplayFast.packedGroup 6 0x339c0c88d908bf7039401245f78b9617fa2f7c4b31a6d0e1637e889e86370e1418d45ed80aa40422f5c1c50615174639d88aa89d7174454884eb155917861eb82cf06be3dbc37e91568ba313a42728a9c87e30fc48b145c993260e7452843878b9217421b3c367070d1766243848100ed17466cc855f1c390ede2ac83b686df17bc1b745c98aae156c6cb459b9592295c1cd8a028b1f044c1598b3684ab095456f458b95be28ec1a68a088ae3310c52a8a3302262aea2b0c1dd07d60284412425584aa2a6a042c0cb010915665a88b7289e310ec21b868e899310cc44744a783ba108420a8c7c88eb0ef42cd4441945a0d344fd44078d921b1c50f44059c263fd46e643e991ea1dba1d7c3af214a0fa400e8ac487d342cc1d790a5003a14cc55c43e1876a17821d7d0b302a90e2630c86210d190e1e1b28076870b29741df89d686df179484785f0863729ec1de89f2803b007418d807086c730b44bb42618f8a1d4a12fc36308b90076859825f003a0c6c73b8e6106ae2bea12fc31b003a19d47c48fc9057a3bec28882611e2a097c1d583a70df618a4310844308b241e436c8e9710aa25a21b1c44321f90d5e3e585590ab6365218dc6751e5e0072142c285051e18ba0cdc19b033a334204cc099063606340c88cd0863733640cb8d44813333f46af818b1af1007600e831b00e307741f58a6e803b0074038813306ae3cfc84f8511086602640b0845886af00740388133053710dc2884071803a3cfc00e867506ae10ec18d8ee7213e314c03881390bf61c1414d8fcf0c2e05b42c78e7317050d5e18d801d06ae3b9c22c84330a2204e40b68e7312290d5e0b08362857f0afc22c43478272144218fce071ace065c685431b803a19d449743058756110210dc21b16310c0e05d893285fb0b5c47d42f7808e0dba17ac5472319042e08d810a85ab1c9c82542b988860fa2152c12f1df507462f681d08547191c38b4037886e00da134c6cf0c9d07ee3828406836b194441c41818c5a1f7a04dcdd5032a35ca00ec01d0e4e06044a58ec90e4a1bec04d849706da06d40b08e4083c32da470141b5888a2dbc38c83868137007439381810136059c0b080988137060437d8fcf0ec200743938181013627a20c0c4ff0cea3f5485984f10a023ffc00e87250df619d40c0873f140e3f34152801d0e7e0ae41ee801d0e7e0ae476487250e4e1bec27f870b02da09a40da8a2510ca39c478b87f903f60be420588b30766091c4e38b1d124e2dac15186cb10ce220c5c485c9118e14dc6548b5103c10ae639285010dbe0cac56541818a023ffc33a8a071f9a0602152c2fd10a906060c08c0316962bea0c0c01d0e4a1c9c37d8181099609be152886683031afc41d84a706561c4a04dc31b15f5007600e815f0a3a1bec00e867501361a94532872b0bee05a44b2409b803a05a404d801d02ca057c05f409b8df6007415c873d075d007600e8161003a059c04d84cb1195026e00e816701361bec28084ff0db63b242238faf01321c843b7809f00ee060435f8acb04de0b3c5b3429b9f5e05843b741818e861adc4568b6682ab2bec045c8c11e550076859808b02b6418404d84590c2e3f3c22386fb0a023b2400e84cb099e1d843cc815503020ecc1378721117227a428a8afb11822c02137cf7b1595060602a86c11595055622c8fe307c100767648501011606a402d90610136116427f801d1f9e1bec17b8761071211d41d3872b0b260a6c4d58afb0ab21ee2045c09b08b23f3c37d816d01161b64390907916b627a451283850ed2156c57d408b8136111c7e784ff003a185c045816d08b21bec385872b01e205541d283a7070a0d5c46287690996132413781811b0d09be17a826f13561f2c4cc426f8f72158457d408b81361bec36b864d08ba0ea4045816c813713fc33a8fd5216619d47e685011ffe05b4764809b00aa1b6413783850cea281c2808fff080909be0da8a250766076c83c8346813719d450385011ffe05b437d82690116026a134c4f102da1bec1ab838509961c4a04dc6fb04d2026c4268760813714047ff816d09fe13c4764809a84d314047ff816d036a1bec39584ff0cea123402d8a0709e23b2404d845f0bd6194425c83b3061e22bc782826f0e25026e51286fb0e5641ac7db84510bb2102c04d83b3061e22bc16a86948137026c13481550c5603c2079c31f01e60ef453142f9860627944f3852513c50ae669384cb00aa0c141d582f90d7e327415c89aa89e329944124475a0f2104424c84e088ab0e0c49f89730a4e257a227c6a122950bde30b8fe308b2111c37d82f707660f8678a865104d20f8427842f78df60bdc18786bd1f621f521dbc57115910e2637d86a718ba13821abc7431eb90d1e3288a5b08bd0c6e34d8aa10a462afa181c3030a4614a44f7430393d6149c4f842f58e36347c6c58d951aa2364458a8d930056084c061831b082e0d5a15fc43316e90a6e68581991acd09be1c483d684d7048469541d183a2192a05fc0bf1ade063c6a8425d81963b5205fc17d16c901a603480bf09be04e412e806902c602fc45e41e38eae1d64350887c817f19d40348139025a02fc0f1815d1ce20a6c7e4850883c719d403480bf1cde18843098e710dee04e47e4850908ba213424282c314521b6431840bf80d202fc0b18faf025a06ee0ae876e817f) (ReplayFast.packedGroup 6 0x1dc30a83250d5a189c35d86a5006e1cac11281be82db002c040813d00e2035421b807701a21854192862706ce1754111884702d906fe185816d84ce05b20b4c4ad192503460058081027a08440388569037d0206606800b00e21ab435288d10e59013e41c81dc809b0774605858518c5002e02786ad0d4a002c395880700e1002e02780810d5a1a9409f8727044e01345798071086e035c005803707aa07741f5857b0afa30641b1404d809a013c35d857b0b02034418881379f1e05d2068c6150d4a02040278227027e07741f586ad0c4a40d45378437001600dc21785610af6089c1628227027e0d2c14f8e9f057624144528885117e0bac46c404f809a1aec02780d1061a0c2c0ee83eb0af616042b085cf01fe076402f877081a3013402781dd07d6209430a83250d5a189c35d86a50e56227413387cf01a205741c985cf16460d645f88bdb02ee2f12068c1dd0af62d6445288a3141a28144fe88470a5a0c041f68bf1175631842ac8200809f07741f58a6f104a034404084370c3a189c2bd86150afa04fc393800b0d12013c1b28367121e2414484842f177e17044bf888c809f020439381dd07d620940268615064a189c2ca826702d2092c0ae8c65009e165409b404f810204fc0ee83eb14de10dc005824b104a189c30a804d0b2a099c2e783590f96013c35d815d07261c9c5138325005e15f42bf855509fa3ac42538c010a6e2c8c08e8bc48497020439386150c3a1a240ee83eb14de209421b824b1fa904de2ac813684970204393813f03ba0fac53784370016289c2be857f0aaa13f475885b5094e30041008bb482db2c8c63341698c4e185413381dd07d615ec6308c3d192e305451c824a826f15ec5018ac91582258c4cc404d809a020410881dd07d61ab43528447104a201c39584370e0a120c414404d826e0204108804d00e210dc7f84137810201c421b804d04222cac284813303ba0fac41281610b9e03d2026c615009a07741f5862502d2117a026c0810a0614142aa857d0afe084475881dd07d61ab42bd86a500e204dc395804d094e16d40058a2719362ed4259816d04030774017807f16f104de30e80811cde185450786250d72146c398855504221c9c3f5826b069e1fac3e786bb061e15542be857f1d6207741f5861d0c4a189c2bd86150b021c8c4988c1d21e2173c0128faf01b20a5c09b8ba109aa080425989c0826f01fc09b81dd005e14dc0d184150f362eb43be84b320dd09ae2ba8bfd18a22ec460a826b00fe00040d1421189fa0eba09bc121024e2ea2040caf1010220c443f8615010205a4192807101a2319409b881d0d5a1a9439485b3186608ac13e828b00661e744a88455131104c652b8999073a2b22026c1dd07d61ab435c86b30af61a9411182fb009902060988759186604c4038881d02ea15ec35686a50e52201c30a8a0f0b02020410885c506aa1eec2b084b88f77020431386bb0c2a0c441338bf3108e215c4a847598c2a07741f5862502c2117a2e2cbab0f76036c5e245019282243a098cc33026105b66388c8d164d04c603887df103a1c2c3fc850102da2b5c0688c6500fe07741f5857d163a11542e780f5026227dc13e85c51d0e077401785b50eb2309c2568f128ff31c2c3fc81dc907312b42598bae906318540ae81dd07d6189422f481d8d5a1a9439685730d5a15ec2be86a50e5216cc2418ec08eb31d640ee47f997f62e845118bd48f771c2c0ee8c5f0f762eaa3fac8d9114a0e6c48e47cf8f9e2ccc1068c088fd715ec2c0889d075612e23efcbef18491f4e112830a8f9f2ccc61847cb807e00f45de47c584b6407a3dcc905122e170c48447798b46255a2e6c06100be1732324c66b0ef117fe2758e1c830b1924481417b8bfe06140bd8cd8810f021c3174785a0ca456a3bcc68f1fbe1a323acc415083e31e23abce7f08151d4e105868a8e6f37cc69d82e71b751c6e5728a0d069a28f2100cb5f17d907e610081f88503186c590420185020802135c71b024e09aa38dcd890246347238bcac70e2e280a38cc91b15bd136e35086a709b514060ee8bb117c6288c64744cd899a2dda27fc50109fe01da230c3f508c11c5e1a68a34835f06bc59a444188822a2a1b4c06d06d1019632880648e0b04fc28446df8f9e2ae236dc9fd153a0d3451746d7854227322a1c54314fd1b2e8c68a808bc7140c3e645bd940228cc1a68aba8b53120c321845c83d72a440f58aac8b4f28cc54982b3157511de02889d688c70a844e7405180a22762204cf890f7d07be0f785e31c790ff60988fee833f067c57242358e760b2c36a89f4846715e439a86350d86171c3728409129e21ac4348ef11046206c2d485a70cf2441c388820707fa11dc231812b0ef2211407d87ab046608d415981e681bf0b2c06f41f38ce207cc2de46c7903a4382360c5c7129d1ade2488fc28d371b3c467469584824622327c61908ad0b7637a82cd1611090e4868ac4814b090c16e81b8807700ec05246198c321884343464b8d4e1abc39541e183c23752064c0c90c8230da324c209042636f2155c0b30162339a154c2a9159e0aac56f4647842608546f146318446075a2f4caaf14a60e6c4ff45c98b922a7a2f3c2ff06e501f62f485e700ed01ee03d807d194d18ae6508e811ca118a6167830c8c2f230c084893a81ef049407b45ff9ade))) (q (q (ReplayFast.packedGroup 6 0x51e2608d5882770e9c3e3813b047620cc0e586511b3e05ac0b88147046e367c050823b074e1d0c226833b02ea2d3c59285b7076e1cbc69c8df11c3e38746ff8e0f05ca1c3c50e4237814205d412f80731df5051e1d38feb028e055c6f58181870e458a0b8c3a7028e05c48728deb0ad905c61d3823b1066367c11081a512a6201405084c90ad505ae31083a7027640ec78a8d9f051e0e9c11d88330442035c34082c2827704ec0a3c2df028e3a9a09dc0a1074e08ec7d381811d5e20cc6cf82210ca21d0c0b888371d4e0a1416b813b0cd605aa0b8c0a1074e08ec7d3817103023abc4198d9f044219443a1814b046e009489a828507ea3a6c22d86a907ed05c61d381811d5e08ec4198d9f0442028403181a5109a05c41fa8408846f051c0a5813b004a1a04230416b874e0604050823b1f4e3abc4198d9f044219446df82df02761a0478a413b83023e24161810301a640d40b583f5046d033e2a489fa813f0e540ad9018813b1d24067809d0906190c282813b1f26027c1b7413ba14a13f417a40cf813a1794254409d8906190c5a486190d0e19b42d48457013a018400b83f90ac21b64839409d890618642d48b49144204ec0b386fd019e190c343866d0c463b6c2bd86a9056e0aec0ac9147013a0e4c1ec42b789061864715413b94422d2424186190b52033c32186870cda3b6c2ba857f0afa156415b87a10e5e04ec74f4559819e43a42ac81590c9613f429082f48aff033c3e2457d9692120c30c85a9019e15d402a857b0d6216e4510457b8e52178c39545759692120c30c85a90c86115c343866d00c2005c2b0909507f1158602f80cf04b60aea2acc72f104215ca2a1c4af09e914b66ce8e408a3739740d88d49222d0c76677831d19a113be1538b4c89ab13f403444cd8d8e45da0dbc6e30bee06da005cf1f001511462bc86f10d6e197a06fc6e501bd072616981c886030c041b5444d88a2113413343fd89e21922043c3fd010d0bd657c86cb15f20bd42a144b987362802253c2850d1909ae322826a88c743ac3e190d9061501f631f807d0d0d11562fc8686888f169c52a41c983920c2a1dfc3bf13a110866e4842b168638bc8a44409828e08da018c1450d9a0b2c1cd874f0062218c3078f6a880f1bec3d7830e837306e456f43fd8aa2154c53f43ed84ba09ba043cf791561002e005808687ab002c26643c780160ff2064c00b01910ebe005905286e3002c2f6428580160a121b6c00b20a90a460058290868b002c1a242578016095a033c00b00cd0d960058854810b002c0424363801622c21acc00b0f650d56005836c868f002c74b433180164222192c00b1da10c5e0059142861f002c32940f1801603c2180c00b06610aae0058682854f002c7f642a380163db214dc00b1fe50a2e00589ae81cf002c073427d80163a42135c00b1cf9099e005862e8497002c35f4201878628fa0fec34d10a107be40d86350d9a1954870867f0e9a441c2e38f73040e00fc2778679062e07ba0fcca851e762642089c11315bd07be06187fa83bb186c3118686835f06bc56f41c78a0e1c4a089cb55148e044c53841bf909e28ea0dcca430b1e29aa06fc5790b8e037a0c5c463132905fe0e381b882f70f1c4e2416d876a05ea0b4c8fd03f103d6342840881a3023c155407f8d86101a038c67103dd013e18a85a0806f1b24151402f8c7a0a9a005c00b009e018402e80370a2200bc0ee83eb0c4a18540388a7708bd01c60278169006e00bc0ee83eb08aa20940ac8c64809f00bc027813d006e002c14d8070809f2b5c068807f1936013c1808037005e07741f586250af618542be857f163a20940ac875701ea458c0df818a81eb07746488bb317ca31f4092878281a300bc0ee83eb0dd101fe56b8c9b009e0c0401b802f001607741f586bb0af616042b08a6f104a12e446681670b722d648b18a1f0a4a285a026c12f1ffd00de01781dd07d629bc2b480d0805f002c0ee83eb0af615f42c0802f00be011c02485cd006e32345ff8977128615840ec4037805e002c2bd857d0f72002c01785cd008a010c5e8817f172d00be01b800b03ba0fac2bd86150b0205b40178a6f086e15841a3804d1e8a14445d082011eb204fc2598bff1222250c26a8a18809b07741f585cf0ac205b45378437104a00bc01b800b0c2a1604352807f1e8a14442df8f59027e04cc48880f5109205843aa8b591646013203fc00b1e8a1444100813303062f42017cbfd00fe05b401b800b03ba0fac26f8ee71e8a12f40178077086e29ba017c1dd0402325c210802f0afa160408c8139027e04cc5d88c51179e036c10b8793062a0c740fe8c288403002c59e41bf8b862c6c596418b80162ce44da8301163d05b601b8c3322c505a63ce800b0b9a012402380450afa325c6148c7b13121de201bc07102d2326c24186250c2a15f42bf87570d5a002c0ee83eb0d7200dc2598bb50272425c27085cf06b105a62b980d18906077464d8169006f002c01b408181ae10dc3e64037989e002c2bd857d12d6002c2bd857d1651002e312803703ba0fac038805b00c2020400585691d26020400580710ad218545078037008601140ac8c6508aa2f8c5e7818b17290206040800b0d4a1ab4394869900e1020601b8371001501360ee857b009a22d45d5403781a2211c0b6800b010204f403880d5086e) (ReplayFast.packedGroup 6 0x1df4015811d03420e5c0248d03008e33bc00a804b0ea634340428ce901261dcc1038001012e33fc002858300e608f2002c04719de081c000803319ee0124681801500be07647c78247194e08dc002909b0e4e342204bc593026d024e0248d03002e1054049408585c2011466880351986161c3c687a5005604740248d03008e33bc02582051cd2128c7718ca71a0a10542298cfe806b0b840198cf7008e33bc17f8ce9006a021465382511cd21e8c3bf8096810b01140d081ba806b068402281bb016500ce023804519a20c7404d80b9006a00cc6614035808a334401a816302ba339c0bb8cd8806b329c014809b0092340c02e80170176034406d841b082a105c20c8d0d19fe34146848fb720d633a42c18085006a120c84f40db8172011c022831d19de0824668811f00961f4205dc04519a2055c0c78cd88173005402f82e1017233a40eb80bb04c633ec172808e8177017c1708015017233a40eb809b008e011418e8cef0412334408f80491a06012c653802901b6330c08582e50f2e33ec12c800101760ec434584151a1a13e467f40db85c2204205cc04505ce0b8c6618cfb02ca057c3b7409b808a334402484c51a05024e7db8cfe811f20446614085808e33bc0d6804519a2016c02f831d010a330c40882e11dba1e7c3d187a90efe3914181827105860002042c2e700671e5408540058872080c20c8005040e33dc00080d70066334426185b10872035c0198cd101b61e242aa833a800b1064673812101a200a402582091dc61dcc3c68af7010a12c467f808f19d20b9c07b80050125023e11285931f6e008c7e088c6810b012c0688ce7024200a4369877280e712cc685403f85d2161a004cee704223932000c08f001200046c38073007e26ec0638a2a80e700046c3803f011e26ec11d8d290002361c01f808f1ae626ec0638009188e44cc6ef81a91bba0ad4039878d010a1e043f98dda811f00046c3803f051e3552033c1391e0a40f4774834480a704e4096860901c6349c6a684cb06e100fe01f8d29005604bc0048c47137a012c678805317ae41dc7ff80af019a019c6ed8cb11ba2048c0478d731c460cf483a81850efe026c4808ddd1bc20a2c773408f801226f45eb8cf1019a32c40d9803f1a52311c029800920ee019c6e8812317ae04bc7ff8ddb015e26f4025802b0f1624047478fb501ba37846d282e1130e164c7dc4053801226f46788053106a056c8598ddf0012338c1db40539baa06446b9403f80a6374462380e3025e023c81486091a9a058c1a2833d196237746de8185025600fc05c409b816200a404d40b9805204bc0048bd71ffe02bc0638ddb19e2026e4449074811f055c04d405382ae35cc0718b17032a3752004c1291aaa00240478ddd024a34a4071812b1ba2014c58b809a811f014c04d8009025235544d6808f025a3e6469481231ba1023e00481291aaa311c26884fd0996092c02a8d271a52048c1908dd080a7002408c81291aaa014c6c381571a52388c0918dd1065e410433e4053824e002605c80091bba15a46ed81291aaa014c2678dd908ce105c0208555011e35cc0ab8f051a5200ac82084790cfa337419e81850fed023e0948d550012377402984cf1bb212f42b48ddb0aaa064c67880070475014e0948d55106a35cc81480190326416c6784009825235540048d29025a002469480b909c6074c25e855500a613d420f818680a7055c0e98ddf1ae614542aa8803102e14aa004c0b900a6377c25784e30252355402285550ad6235c6f08427011e12f47a785431ae6202440180eb19ba1eac3be8ecf0666375418a8dbd041603e400481e704f209c412e8cf0811f37842138ddf025235542aa88351ae63d3c25f8dd908563efc81440539bbe12bc6e88053056a35cc05c80fd05ca056c6e94053817237440478cb11bbe12bc2aa879110160fbc6f0878d0252355409780cd00a609f421c87ed043e080c6de803f18ae114c6eb427d80a604a46aa812f1ba2023c6588ddf095e15543c8880b07de37843c6802b188e376c2118543097a40a408a8faf00963b8c0c288e1067a12dc1a0827c80a704a46aa8ddf095e15543c8880b0fc6014c2a184bd106a35cc6ef855512dd023e6ef84af0aaa1e4440583ef0fc61e343d282b71bc2377c04781291aaa15540008d8705be25bc6b942df887204bc06a87ed043e08946de8da505ce3e440ad853a856f1e44405878d0f02138c6ef81291aaa15546ed8573084604bc2a187f3097a2682094c0b902520a3e820819919e1074e6ef8ddd095a061e6eb8c470002361c09a8157030e355407186091a9a349c1b88165093215ac04d84310fda2c5c0d1c3f903a6224a0c3c0011b0e055c094c18f1ae502e66c380018002060c6aa4001800237740be855f031235cc6ea80eb162e3744094860902ba0c5419e8cb1030a02e458682e11a4d04a66948ddd0abe06846ef856d095e2a52000c1891baa04a40998c47030e05f46788d7301d6388c7748f831f760cf41a28faf196202e469481851ba232c40158dd90082049c6228c41051e068c29b879b0002106c20a8da51bc242346eb41298312375466e817d1ae5049e6238129024e04740908ddd1ba23554694860901c604b419b832b0c16132c125428f8ab6377a11dcfaf196108de4b08c0512e905ae0b58cf308ce33d20b5c46b13bd)) (q (ReplayFast.packedGroup 6 0x1438a411d800a164202cc00500b104660028a4a8217001440c4109800a17c207ec00506b103e6002830481ef001442140dd800a20fa06dc0050b3103460028804817300142cb40b5800a112a04bc00503a9022600287cc80ef00147e24061800a1f1a02fc0050f7d017600286c480b700143de4049800a1eba023c0050f59011600287a0808700142ea4039800a1e1a013c0050eb500960028076802f0e940129015002d009680a866b069e190c344868d214a0b447bf8025004e08ac79e8180804f0014168830d0616089408085d8804b025c27b830c802f429400282d1226219ac7bf8643002e3fac85c839302d243ac231862d21b202e418582210576176481a90490d0d005e002801705a20154321866b0e7e0e2c0a882670886009437f8e6d01e21282012c0050e7e19ac321838b04ce110c19882d122623dfc0da80050c8643ac86c830d061603941108025057617640e6806f08a9005e16891310cd63dfc41787631e3a3bf41c8885920761abc044800508c643ac81c90d9081e0c3415c85fa8027196411940118cd6099a002c00511e2010c08c80130022012402284d90ad21dba002c0050a9a2392009c0110232017402180451ffe1dba008c0050026005c47f8011123a23ac29188f9200e216c859814f114a0e5c47888d9078218da00bc8eb002e247400980050a4e23e42228dc309b9005e00981410232401c2db8ee5227e2294442890511b20e64118859d05960e043ec847d1c622d142418ec909663c8a00ac71b0db6149c2de4013808601141ee8005023201240228b2509b21372008c52911d5001600289210072004402d805f00260b0c06d86e1008e010c484890f117622340f28d9f11ca25040518cea80270f3c07c40118072018405a839700220ecc06886e1008e010c48e8909121e236445d88a50caa009c446867323060a7c3608e6f122d004602d80130022005400b804300be0eac16280dd109e03f444d80f70d3d037602a86e10212247205ac0390dc202d402a80d101ba042639a8909121e236445d811d059a23ac159891702161bdc26a872911ca23c42df845081bb018406888d311ba2534159897d021624d42a7895a81a3213c021888d01ee239205ac0610fea010c022913a80c33b2402f805d200e0dcc02380451c8e44fc35086a905b500e62418118800b2484002891d0232016c03084c70919001602180050232017402d804500be018401c80b50e961c0424689290ec6028c44c83cf03520fa205ac6e1007225b40218005009201144a8892907fe358c05181091132213c46440398dc2046408f8121165624ec2948e1d09da034437b80491c26387420c80471b9a255c2d185a5080a15e444087350086001402d803900c21234492833b0cea2d1c236800112aa037405a8277040e0ab431c897b049221aa090c74500860174022874b0706048208fc4bd023e12f43708043000a0124022894712460ffc0518d631122213c30b41219ffe0f7208fc4e50a522cac70e411d8d9a23aa08cc8e50092010c3cc410b809201143f340db8e060f3406d40fd9282000207cc29d0f4e0c9207bc0a3000903760248f211c262554787897681b70b5c1a440d1a31e13944ac40c98de616aa060c4970e821bec44f40bb857a293400040b98bae2052059c01b0faa0d9c2f5409b93fe28c41a68aac812f251483640958daa43e2042cded098a356a032c0850fea025c2cd8b23072e449c0328094812f021429e8a8c810b025c5e180850736026c52e866b164619143a090b301423cb418b8481224e002c2f4862b1392293c2cd80a314a214a42728d010fb60ffc18c84de8137025c5e187f516460e5c33a806580ca026c11c844a81370c5c0508f2d090a20347af9036812f11146e185510bd1025643d8c06812727ec0678a01216614d44ff4085819e0214500408f8dfe07cc0fa83d2810b42cc4fd854f13fd019679690bf086202847e68307093e019203dcd9102f235e201fc719000100d614680c8806713bc2688f42800b001467d80450066056c137403399b201140c78cd0800b00d401f8005073a02844424005800a339c01a816319860114668803305c2161c3c787e11a1605640248d0300b6017c1d0824706ee33fc22988d91d4a1a5412082810a020002039cc2f000100fe0199007123900ce0028ce7006a058c661804719de0114668803308d201ca019c00519ce00d40b18cc3006633dc00a82470c6233a417488a4806b0014673803502ae336403d8ca7006633dc0238cef007e0b8417f809519d100fe4088035994e00cc67b80491a06011c677804519a2017400a8cc3007e33a401a808509f234342d188870b762422042c01700c20fe4661804519a20b842c3878d0fde011c677803f19d200cc67b82f30236001467383970092340c02f804b0b063d9c2c98d0d0416168c20d83b10ba6000433a8e78806b00d467f403f84a211a2002c3970342001401f881102e900fe002803f00e733a402f80150142075a01fc005008a334408e80491a06011c677802d040a01cc67f80851022330c01f878d08a6128c6824085808e33bc002804519a2329c1288469011d01ce01a8cc3000a204201ac04519a201240398d02800b0124681804519a200d46618005016603042298cff00e70ddc685400585c2011466880351986161c3c687e90f02) (ReplayFast.packedGroup 6 0x5ae6ba85151be1051e0a386010a96051a05ec0bd1c1e17bc7064147875a04fe55f8553150104e6371839905963eac4e84137857a1b7c000412f9f8e2ada096cae711aa2ac2095c22b20d900461c482810c820042092c22b07fa2c2a091c8ef1dca19d409184771cc2213c0f58545088d048e2e588ef0b6e238c20e400d8ce63d7c006411f80ee000208cc70906a90446420886903de1ff2085d0b314a904261d281570211017e02f8d59097e355a084c2d108e5036e30880da8207132c08141018792080206ec17b13b903668098e3b0d1102066d48db70e1e36ea036c61f0531019e78a80a114b5014e03a806d115a009601281190fa5005e002801706ae458a00bc56f000b005c00280d9090603547ff8e5f00a501660ab866504460c32029c1010cb900161688005061a0c4409f8081044610bc0298e890e4e214c17b8ce10e660a5c73783da80a70b44002830d027e0c44111810a800b04e4002810b05a204e4029805910a608ac3e9405980b20b441c9825d0e863384033815704dd016616880590272014c33682411e4e44c414b9093071d016610e82190615014e091811e800b1d0c168805300aa016409c843701ba3a940a5810907aa121c0024109886e027428440dd886e0e2c24180dc80b304e421b82d100aa3c7467090c9207609140ae81110a12122c02c810910a5044638f871d0616044442940dd8272144406e85088247089c37c411181ae407a086c35b06ba0092082c1090d1d01ee0b6807a81f70b648b740ef8a92152c54740ed8ca2097a075cfaf052503a645c818f16d903962de816b1501038e22085490b7903662b683f0818f0c2418882cf20d9031632184330876193a008c73f002102f670784af10e501ce15e8072816f0ecc5918002814f0a1415e40838e760b7203bc18b1555017e082814680af10d42c6404d8432146a020ca1b056627e201dc11d00be15aa015c2ab0435001e09c83268007001c0018d5d2276063c8208d768043000c010802b08ca00ec06281748077000c6ae8d8f08ca05dc7398d768057000c830913a8043001c0ab800301ca3572003c0031aba060c6c74005826e1bec22784e106ca126400280488007000c6c7812b004237f400380031b1e05f481e8d768043000c271856d22c5001e0018d8f0256458c00380030add001e001856d000631a4029800701d63c148a78c1b04ba370c7938082800f05bc001c0071bfa03a40018dfb0aba00840ab802b08ce11ac6fc8cfb09a6031c7c58be70a421824427856b15f500ae01081571aee001c6fe80031bf6108c2ae8163196a02f457f87e48043001c001856b000e37f46978125000637ec211855d01d212f40e1880315ee00846bb8159208232d483a8cfa80430504010400380060132010cd2f1aee37f40108dfe800703a425e80071bfa04bc6ff803b1aee055c6978159005604942578cb51bfe1554068847f040641040258cfb20ea02c43bf800301f637dc213841901c60fe47008df90bb6102a01dc0071bfa03a46ff80211a5e050428e8515025e31a4068847f1a4e2a4c256818d0c1237dc1f1835b034500860a0851d095e06d2003cdff000e20d46bb8515025e3d0c814812d004203b40778d2f1c8231a454984b31bee10cc83c83850a19001e01d85691bf6155409784bd09f6133c6fc841708ce010402180010186001c06680770eda08ac6e38e010cee168c23d8f110805010601d85550ad237ec25e84cf1bf2001c0208df502b206546bb40419bca133c6fc803b09f612f42b48dfb0aaa04bc63480531a5e048c003804100ed001e0038cb48083080c0368c6900a634bc0158467000e32d402080c3016e374c0538cfa8083105c02087f680772c9407484cf1bf237ec23384170076010426584d1097a04bc6348b4d0066182401080ed00aa34bc01582a50002030c0868df708021fc408883231bca036402b4111805631a414d87250c8e379402bc12300ad04362199079113e144201dcbdd196a04440b981111a5e03a408684cf1bf2132c0978c69208233ec237819d1bea2c5c19e83af054a37946e38001030a048c13b803b0826106c70087210a210446634805281d304bc08888351aee006482d819319f503666f282090426085c10780e91b8e374c7008dad01b237da0c6c12d031a1822074cde5041e03a46d6418d8206349a095c55b1bfd03a66f28c690412084c10b8dc71ba6073c70040e5831e35da071c419083e37e41ef8df681b306c425b8c6901c603646f28e8d1bea039407882a71aee06346ae40e5866a16ba071c4b7044231a407180e501d2403414482870131036608e8dfd02560d2c20f80d9003200840d883eb044234bc093914d03b6160c7e983f2839f3edc01082568377142437d8510836b145454941b3878200ba018c527006106b6320868683433fac16890b908c5057e33a82bd00021b5c4c940358c8200d40af868c8323149c4d941878472439a0c0c3c11d6905e614f908282e30b3c02a812d06da0cdc186416986b6073c44941038e120dc2073c0e70205057e0658290801f19a4244800e81f303e40af403980720a8a059c4df0ac5001600280b282bf00140b8413b800a04ea0aec005080d01f6002807c810300140404151800a234209bc00509fd03d600280f4825300141b34127800a2cea090c00512a5018e0028062823f)))) (q (q (ReplayFast.packedGroup 6 0x4a43cc80f51552028c68185a31a1904a657a81e51481039e0ff8e592131026e38086f70dfe1c0c00a8995013602045188aa9155a2aac31a84cd053e367a04dc701139d01f600a87030e021ac403e80170136261478689a481371c0c37b87011e3a0dac04d8de680fb273c1e18a30802f05bc74c8394802b35ac02987030dfe1bdc3808aa514622aa455689cf045e0f0c4308aab0cd600541d28017000a069c0d2810900fa3a940d08280802b2ab4518809b13fe0b240fe80150bba16fc14f9057154d014e380853d14fd001e00381a71c99001e0b19133000e0114281813502ca05d435386b50d7a1abc073812900a6192a0bad133000e055c0ba8b8f1cdd05d672082f4800f058c8998569000e11620b7c2411e3d054639681510e5105b62a88076802b198437987c8801f003c00a415f801e06ba0a6c00f180d019600780648293003c1db4131801e04c20a3c00f033d04e60078b22825f003c2cd407f801e01fa096c00f05f1048e0078a74823f003c4ed4115801e2852080c00f14c103f60078b0e81f7003c54640e1801e2c4206ec00f15d1036e0078ae081b3003c54f40bd801e2bba053c2d9016902460078ac8811b003c55e4049801e2b92012c025017a3c5c3809169034a0242012ce6107a602f47c58f170e0215ac0e0833d0672012406c8e6107a61c0478b80bd0ad60704197833901aa3e2c43286210c46184c80a873f0fda023406e802509320632046c15900b2029c4258082804b069406e81631a4e0234878802501b5037631481730142020a024c7011e2e15ac0e088650c42188c309815b02ce023406c87ed08be16b426b804902fe1ce206cc47f0ad502f680a80bd01af42cc05840a78c42184c39f80a701a6003205ec0bd001e42cc1418abc817b42cc2b48e611f1621943108613202a117478a815902be04dc2938d7f0326342a058c04115710246210856a80f301e405882b1012102de306869a812b1d9c3b286211001024e293874c811f39247c585728117003c2e44083801e02da040c00f155d01ce007807280230af408f400f8022401c00780931405014608080dc807f12443688082806b0af401f40119d92003c0088ac7006a14fc5734035801e014479f8011153a00d42db899f158e020477e8533157644f405a844914be023c1cc852d02b6055c72983f922990206008800f00a22b1c0408e5302b614cc8188aba8103003c0288f3f006a41dc2db8011133e2b1c1708ad103be17e40de8081202a0aa46dc85571b69020629c8aac80a30144859800f00222b1c26f838680a3003c0088ac7006f14cc55d4011801e00448b14035801e2632008c011216614cc24a4011802200d40408539006e2a8c2978a7e806f16dc4ca870b09d60b8489e8a5303d60b2c1cc87030bbe2a9c028881b006e1a4c59885bf0cde341a028c23107320b2c3eb900f032a0e02008c2e10e16004429c809a802316dc01a808100d21c2c17080511dca213c275801104e6057a028c70b010200d42db80690cea193422284eb1c8e1a9c36e8e41203a213c15e80511a1200040518a44806b14cc01a8ab9216614e4555403581021c2c170808b006a3b94008403581021c2c007901509be025404090150cd61904170873d0b6e44f43c287471dca0ed401a839701b202f44c7850f14b102f6320866b0b6e0b8406c82b3017a28dc5428aa7109e1b9c24889d5046a028c5c840bd856615dc287898b132a213c3738491046a260a04ac00f0e16405426f866b0c820b842db89931dca2a5c06c850e81171c2c80a84ea8103020489e808a810316dc29f8533157e14fc55080810a7e268c531839905961cec11886c9028205340a483810fb21f5c05e8add012a123c7b940bd801e298c16589a304620e641c087d710361f043ec847d231e02f47728ad51856167428b8e310e1a12ac2e840bd84fe1c1c38583b501e63f1c0fb86710b7e1a4c096834b01f607ea04ac81b08fa0b2c39d827f0e7a2b74372809518aa38845588ad50b7e1b7474180fd0b5a0ae2040ce41092e021a008c011227e2952008c00f0022091c5598ab51c86020405e85bd0e06213c06b86a318561a4436f40d7956a2aec2df8b2f0b862ae455b84a50ec610fc3ba80d706a102f655a839905960bac2cf829f0b7e2cbc2528ab8810318ec2bb8abb0d9223dc1cc823105961cec1ba8571157e04e43718081168a1a8c2cf840d103e209c23e821306a61dec3d8885d01c2094c710871109e61dda040c5bf0b8604ba008c5b7132d003e0a385b7001e004442788ef026e02f4020c54915110046764800f017a44fc12a400f8906010400881471d923b942db873d0c821d1c80a866b22b61e140d686a10452020400781210ae62c4c15d835107ca129a040c5f90ace10d42b9816708b1010600880bd028e3b2480385b71d8e17d415e884f1cc228ec2c58115189a356a008c0bd028e3b2477290070b6e00440008adf19c644fc0918b7508b20afc03a8979086a10a42b981df04da020428c804102ca09344dc87368247059c2b740418d3a01040df40bd9c8e051c0f180bd0cea16dc477873d0d421d443b087650c4219cc05381370002151403b40bd828e048c77290070b6e3984130870109b6057c3538d2709ae104405e4123828e3b2433a8ee5200e16dc0348e61057a078c00083970752246438c81230d39) (q (ReplayFast.packedGroup 6 0x31c12d8458804300f40048029000600b4010801d0ad204f402282d50096010c281897880971a3c032814d01e607842a5808d097229c2022c0090ad2440c00e4043834e04843b680eb04c900f600e8029005a00841ec9083001200b401083d7065a069c00e808909f6140c4bc90bb00b900b6010801d0012367c069808909f6140c4bc90b9029e0bd2014c0090ad200a4281801d0242059c0e880ec8053007409e8029075638a2014c01d027a00a411180090ad2019c00e402987560dca010c0090ad23c5c0148021023a1c9c09240298012003401280070e7e007401482270446422c73787610d421ac43578311060100a6004801d034e048402289791b061c0c05c876080430074004802901a602241138020805300242b4804d0d1e038c01483610c6500a60048075001a009409e850c80430eac0228978803b002400e8223005a00741118009027a0dcc79e82fb024213ec014803d1e4e20842788021000100f6004801d044604f41b982fb01f2000c090843309f63cf404584c902b2010c01e8c9d02e2039a021cd19176e063c0b88d14807b12cc63a8d7b02e2063c46f402980120074111812108663cf42b481aa803b00242b4802909f6007402181a702420434115868f009600340418f6105ae027c120803c809700940418f61079600f605d854b026d007600484fb008613f42b4813d2166438c095836b003a00f4012809507ad00f6006809b04ea078470381b902be149c0894029809600a409e803c8053012c0148051001204f428181a70eda15a439380430d1e038c052805d816a0bd2028c63307ad012e0258029065204f40288b0506e5014600485b9034e04a2014c0090ad200a40698089044e0314162402980120034014856900a208ac1ad868f0002020c16b809f04820082028c0290096001c09e8373018e01360268167099101360908008809700241b0802d8a060482014c009027a00a40698227008a4362014c02904e200240038569027a012c6d78d31005a00f66c1850c805b0004106802d1c06030c63687250e3e1c9c1e381e11c12357c212803d02360aba025c009001a04f413a8f63048241740758b8f052900a64108009001a15a400080210d1e0274095402182da02ea00ec68f020a04aa004d001159a035409e8efb0d1e013482f81a920ee4184057812f00aa0004025801d04e23d8c0368a790012008409a82750066380c7048cb71abe109410a8029049e078451d81070559007609e8efb000204bc02a81a920be0354347804d003a4514028821107560bc487181190199014609e8efb20c2417c010805d063603dc028405d8002382465b8cfd042a093c03c401d800201bc00e81e116c6008477381bb049e0d7c02e827507721da4425898a825f04f40d4905f1df6013419183690e4a084407b8083025e212c64540f781ee4062097c021029a14fc09740d5827a1c9c84f404d809a035401082111c9a397a06ac0d5226604d44db41298992043206ac13d21c606a2026c13d009a06a2066c6df017614c4121404d819a0354094813521c61c7c393895d01aa034c87180cd00aa0e5c18983d707b61d0c1878f6505a209040ab80f1029619947e78297009a0f9c489413586be3cfa094c1292266034c0004129853e0e5c1899133019a26dc1b4872506520cb40949087159a04640aa4129872e04e442591831cde0f6207cc2230bcd03d6316916a81cf359c0c78d7e806b0044274803481c30f147c5839e819f269c2a789b0812b04247b2407da02a038a03dc14b02b901de4168d9e80bf033c500403f8aee00fa005c00b0019014e12380178cea00d2006ce4f0019003e2a48a68801b4514006866b0ec6322c007883d1d323e2c5b0400d80a600348a28095002d014e006805f001a01dc02989e114ce0ef4703852715d5014e00689d7228a00340518053077a051467e8e991af101de2a480e080a7299c2a08a6c801b41348a28069011e003c3b4807b00a602540ad81a702b2003415e8076801b0034425400fa28a014c283831f00f6025435886f702b6055c239800f06d601f203bc001026e01dc2a08a4881cb213c1e682d71f02038c8438f7d02b6052c0a782bd015a01cc09b8001048614946cc8ed71c0d038e02f80f9000a406c76582bd010b04dc00085491491017e80d80b0802f2cfc2a78afc801713f4012856c800b1c043818015002e0f3c002856d1e8615bc1f680be800b039c38187011f1a005400586ff0dee406c04284890ad2103c02f83a50009017e1b580e300bd021600b87030e023e341e7801500161bfc37b80e5206604241b5856b085a1e64220808481cb00540d3901b01ce005c1e787030dfe1bdc38086b11d4e03d4752836b0ad63e2c21680e50f3211040b540f585020b040ee40e7802e0f3c07390330e061c047c6800b0dee406c084836b01ea04a40cc8cf6825315142de40f586d6356c0078d6681cf406c00b83cf00161ac42a28ea7026d01ee0e3807a813704247a540179ad61c0400b87030a0e3a64389815b02a501f66f38cf7032e356a00bc7030e021ac47c2801700a701ec7c68098802b00548b2800a802b14e4005c05300161c04552400b802a1c04358800b079e3e044ca400b8e02273c380870300fa1cfc3af86ff002a265404d8645001609ac64a80e7025203d41a7412999de372c2378a7e81eb) (ReplayFast.packedGroup 6 0x14e48b14013801629540098a53000614e452b40138216002e00580130a92293a009c00101dd002e299800b01de002431a8549150627ec00686cf076a05141be400b801203bc00580130a6615244c88a7d150608c41f0800c802703bc0048513001e005c003c3ab0ca2028437b80550e7e0dd426a80b9000e0d1c3ff90f505fe05ca005c0090a2603bc1ba8043001e004c0458097152e00544358e65152a002c022401586ea002402180130116025c54b8577072e1944050818714fa03bc289800f0dee015439f86350d562734339803901fe03c40b94013801218d40c8854910c6142c0048013087a051486a401380120e744c88375008603bc00385331505001e0038375001a00541e940098026002200ac3ab0cc605a4031401380260054023808c802700540468013001614cc04840158006024485985390101004e0248009000203640a3884f007a047c05086510026000c22290b3231e137c07d80210969004e004800100260402004c009010242cc026400981ba153407d40078e7e19cc1514005a1663c6423886af2062001c8b180b302b20012003c04b00d2001c7969031093a1abc35380010e5200240ac8faf0ac62a540988141004a0ed44cc809106fe295a004c44508ba015c22c4007a0621abc0b080059f9e1d82001c003005200b40ac9030800700540018f61010d000e0148023002a02d400d905b0892069c3a0801d126e002400f83d707b208fc0f88003216643340e281cd0066001c7128565000a049c0ad80e8803f00a400480b50036416c00f81a5006e3cdc8148d4d014e0d0c27d81ed0241007601480b50036416c00f801d007600da00ec029002a02d400d905b07ae0f6411f81f1003a000e0328083000609640ad8030803b02d4014801507ae0f6411f856b034a071406840158052069405a8011203600748188069002a15ac001806505a6010406840238052008c008800b203601a431987030d2e05442b54023805202d400f8023007742cc8144023816a00ec0308029009e0194169801b20b611240288023024e07241858157039a178404c405180760184014804f00ca02d400d905b0ad23dc41eb8036809f000c01dc02902b640c201bc19b19fa06646af4029a16602d400d80290152032c2b74029805209ba018c0f50a3d00a605a801f20a215b2011c0090ad50056818815b0ad9004e009800f008e0234007c013001e00540118029028601a4427808f15462a4c2738d0901462742014c001088d008e5408015801e1b0c31a80010246152400b800d076a05141be8a7d028a18d40c885270976124c33d81108027003c39f8013028a008c0068e6110ca00742b683b50cde0054271803300fe00a431a837d0a9228440498a128053152405e80fd022a124c01840238026005e299916280270234540800f028612f439f8555001a3984432801d0cde15b400a8033002e270c4f68897112a0e6c00940178c6a457c500401584de3a6405f400f8002012400a8037158e3984432800f1576014c2a48aed135200a405c8a0a801f003c53940159576151455640118046005c0d2801100760052021c39b0085012e008917e806704cc02a804b00660cfc1b6404b80aa040c019403d807a213c06e804f01063e1c0a7804a809f00f442780dd009a0d8c2a88080809b0374025c54b0119011e2a28080808b151454840018cea000201ec67500e500d633a8136804700f4011402da24a008a010c675058d00660168022802f28840114015a05a008a008c66b0045001633a85f2800335ac002800101ca3d8408b814f01c1000600080e313a6274429789ca800b00046b5901b01c604b2000c0e30002459c000853d0a7229fa000c0011eae00143b08613079a0ed40118015006a011401081e500321d7406490ab0b7e0fec17e801701462a145ab80c11e76004200bc02304f6005c3da40458a7a28b201acf170a7a2a1a010c2a11eae00143b08613079a00643ae90ab0b7e008405181f916ae2a12010c04f0e5614f436c8a84803320ac00bc76b0a7a03ec4078a7c802b00047ab80050ec2188c3098f17079a0ed4138802315062b0c51a80a3002a1edc14f8d9f048500562df8c49212a2d5c0e6807b1d49004613882bd010a008a000c001002204ea000c01101c6008c00c806904e2005c00a80010542090c34e80e5006a0dac6f7898a8023038c00c82710042008c00880150002090c29a8a4880430b44071801904e2442c1d190b90a0e431c03b826e803301f400c814f22b100660728271000a006402a830f05a20e9424d8047071a431c02d85fd021209ba00cc27101ca0dac022871700962a0c0518cf7015602b474c806b0032043c010404b84e23e2c67b80a3150501161388533027604da021c06500bd01060ad8058807b19ac1a740318e76037a00ac01506f100b604e81e88047008c54d402b89224092011c0230a7a2a22011c02315c6154406b8aaa80472b1402080e30046199c53840238046050481880b08047010455c8ac5016a035c4098871001a0ed439f80db1e321af4011837f019d008e22280231e5a028424290f1039622840158eac80530514018839b0596181430183810fba4352012c0251b1a067466f4025831221ba010cd751b1605dc6ad401d804a0032004c009034e00a400e8569027a0084044822709f6140c21980071c52))) (q (q (ReplayFast.packedGroup 4 0x2cbc0db82ef02f20efa003c00500162afc32b80130012001c006802f132e003c43c887710ea11f43b5837b1402025c1d58a93156a203c00a8ab3146613f401f8aa2802b22cc2df90c51edd003e0058abf1d6a1bb455184fd02a90036002800b157e0f040094007800a002c55f80130782001c0058005157e004c004873518d6381454986cd001a28cc37783bb059a3c92006c0090016004c0028abf000e2a4c36686570c6a3dc40218a0105da21b42c4837b13a21bac11688411dda2ada003c00b1526002c0098005157e0ed432b80090c6a1b340038f7100860bb443689d10dd62adc0aa8071004d001e1eb8005800a004c00580090c6a2a4c3668015001e005c0a4800d1cc20f445518a330922181c37a8997000e010c50080b7216d005e0058a931502002400786cd0e6a46044318017132e14f4559800d000e39841e88c9914022a8c0158a32802f00240058607109e28ca00ac00b000a00d4009800b000a2744004863522be280400a8009000e003a00ac00b1566002c24a4005800a005485985391521005600280031529001685980690006004c004801710d6218c00a88231c962a9429485ff2166000c034800500121bdc00d89cf062e26547a4884f1461006e00486350cb611d433c89ff0b7e3f6200bc0090006203c8b140158006) (ReplayFast.packedGroup 2 0x400891630a6614f4000804b15010006002901b000a0004005813e800b001c8598005010d001e002800b157e195c0098009000e2aec3718269000a002c55f800715761b8c009800d10f20602006c00b000a001c2b88a01059e2afc00486570026208c00681b3132d00360058abb001218d404b83ab156a)) (q (ReplayFast.packedGroup 1 0x2c85985490009000e0048001001a29fc2a38003154500368598ee0800312f40008019001100160028abe801700145584009800a0fc2003ca8f000b) (ReplayFast.packedGroup 0 0x180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23949 : (runProg 6 (evenMask 217) (s23949,get4 s23949 0) p23949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h79 h96 h102 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23949 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5344 u32 32) u96 96),Z969,Z969⟩,⟨Z1787,(R (R Z6346 u64 64) u128 128),Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3938,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1154,Z1154⟩,⟨(R u102 Z2068 102),(R (R Z6652 u64 64) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2895⟩,⟨⟨(R u78 Z478 78),(R (R Z4445 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,(R Z5731 u103 103),Z1329,Z1329⟩,⟨Z2278,(R Z7018 u110 110),Z2278,Z2278⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z711 15),Z4732,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1472,Z6042,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5386,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6416,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z4262 u32 32) u96 96),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1186,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1186,Z1186⟩,⟨(R Z2131 u106 106),(R (R Z6712 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z4468 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R Z5768 u106 106),Z1363,Z1363⟩,⟨(R Z2346 u110 110),Z7090,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3092⟩,⟨⟨Z758,(R (R Z5125 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1521 u14 14) u32 32),Z6110,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2613,(R (R Z7500 u64 64) u128 128),Z2613,Z2613⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5455 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R (R Z6489 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z352 4),(R Z4330 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1232 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u47 Z2196 47),Z6885,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z2946⟩,⟨⟨Z599,(R Z4566 u106 106),Z599,Z599⟩,⟨Z1387,Z5794,Z1387,Z1387⟩,⟨(R u47 Z2412 47),Z7181,(R u47 Z2412 47),(R u47 Z2412 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z887,(R Z5198 u106 106),Z887,Z887⟩,⟨(R u15 Z1569 15),Z6186,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2667,Z7580,Z2667,Z2667⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,(R (R Z5519 u32 32) u96 96),Z1117,Z1117⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6554 u110 110),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,(R (R Z5648 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z6938,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z686 78),Z4626,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1429,Z5954,Z1429,Z1429⟩,⟨(R u47 Z2463 47),(R (R Z7271 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z917,(R Z5264 u103 103),Z917,Z917⟩,⟨(R u65 Z1692 65),Z6274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,(R (R Z7687 u64 64) u128 128),Z2699,Z2699⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R Z5348 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u103 103),Z6358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2729 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4196,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1161,Z1161⟩,⟨Z2073,(R (R Z6670 u64 64) u128 128),Z2073,Z2073⟩,(R Z2907 u128 128)⟩,⟨⟨(R u15 Z512 15),(R (R Z4452 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1335,(R Z5736 u103 103),Z1335,Z1335⟩,⟨(R Z2290 u106 106),(R (R Z7030 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5077 u103 103),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1485,Z6062,Z1485,Z1485⟩,⟨Z2582,(R Z7440 u110 110),Z2582,Z2582⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5413,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R Z6434 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2749 117)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4274 u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1198,(R (R Z5620 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2141,(R (R Z6747 u64 64) u128 128),Z2141,Z2141⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z564 4),(R Z4528 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,(R Z5775 u106 106),Z1368,Z1368⟩,⟨Z2360,(R (R Z7117 u64 64) u128 128),Z2360,Z2360⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5145 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1536 78),Z6126,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2635,(R (R Z7521 u64 64) u128 128),Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,Z5498,Z1077,Z1077⟩,⟨(R u117 Z1914 117),Z6494,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u102 Z2785 102) 117)⟩,⟨⟨(R u68 Z366 68),Z4344,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z5636 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6906,Z2217,Z2217⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z632 78),(R Z4574 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1393,Z5812,Z1393,Z1393⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7194,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,(R Z3179 u64 64)⟩,⟨⟨Z895,(R (R Z5222 u32 32) u96 96),Z895,Z895⟩,⟨(R u15 Z1573 15),Z6208,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2672,Z7597,Z2672,Z2672⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5539 u103 103),Z1125,Z1125⟩,⟨Z1984,(R (R Z6568 u64 64) u128 128),Z1984,Z1984⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,(R (R Z5652 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2248,(R (R Z6958 u64 64) u128 128),Z2248,Z2248⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z695 78),Z4651,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1441 u96 96),Z5978,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2498,(R (R Z7292 u64 64) u128 128),Z2498,Z2498⟩,(R Z3263 u111 111)⟩,⟨⟨Z940,Z5281,Z940,Z940⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨Z2705,Z7712,Z2705,Z2705⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z5363 u103 103) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1817 u103 103),Z6378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2736 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4216 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1169,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z6682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z541 u79 79),(R (R Z4457 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1339,(R Z5748 u103 103),Z1339,Z1339⟩,⟨(R Z2294 u106 106),Z7038,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1497,Z6081,Z1497,Z1497⟩,⟨Z2601,(R (R Z7460 u64 64) u128 128),Z2601,Z2601⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5434 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6450,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2753⟩,⟨⟨(R u4 Z335 4),Z4291,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,(R (R Z6828 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z580 68),(R Z4540 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1374,(R Z5780 u106 106),Z1374,Z1374⟩,⟨(R u47 Z2404 47),(R (R Z7144 u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z840 65),Z5161,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1546 78),(R Z6154 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2649,(R (R Z7551 u64 64) u128 128),Z2649,Z2649⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1093,Z1093⟩,⟨(R u102 Z1962 102),(R Z6518 u110 110),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u117 (R u102 Z2789 102) 117)⟩,⟨⟨(R u68 Z373 68),Z4354,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R (R Z5640 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R (R Z6916 u64 64) u128 128),Z2225,Z2225⟩,(R u57 Z2954 57)⟩,⟨⟨Z644,Z4596,Z644,Z644⟩,⟨Z1404,Z5821,Z1404,Z1404⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z7201 u64 64) u128 128),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3202⟩,⟨⟨Z903,(R (R Z5239 u32 32) u96 96),Z903,Z903⟩,⟨Z1597,Z6226,Z1597,Z1597⟩,⟨Z2683,(R (R Z7642 u64 64) u128 128),Z2683,Z2683⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z5562,Z1129,Z1129⟩,⟨Z2030,(R Z6614 u110 110),Z2030,Z2030⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z430 65),(R (R Z4436 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1315,(R Z5717 u103 103),Z1315,Z1315⟩,⟨Z2258,(R (R Z6981 u64 64) u128 128),Z2258,Z2258⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4659,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1445 u96 96),Z6002,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7331 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3351⟩,⟨⟨Z954,Z5296,Z954,Z954⟩,⟨Z1736,Z6310,Z1736,Z1736⟩,⟨Z2710,(R (R (R Z7729 u64 64) u110 110) u128 128),Z2710,Z2710⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5376 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4228,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1179,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R (R Z6697 u64 64) u110 110) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2921 57)⟩,⟨⟨Z546,(R (R Z4461 u32 32) u96 96),Z546,Z546⟩,⟨Z1346,(R Z5759 u106 106),Z1346,Z1346⟩,⟨Z2320,(R (R Z7067 u64 64) u128 128),Z2320,Z2320⟩,(R Z3077 u64 64)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5120 u32 32) u96 96),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1505,(R (R Z6098 u64 64) u128 128),Z1505,Z1505⟩,⟨Z2608,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2608,Z2608⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨(R u117 Z1056 117),(R (R Z5438 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z6470,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4318 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1224,(R (R Z5628 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2160,(R (R Z6868 u64 64) u128 128),Z2160,Z2160⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z587 68),(R Z4554 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,(R Z5786 u106 106),Z1379,Z1379⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z859,Z5179,Z859,Z859⟩,⟨(R u15 Z1565 15),Z6174,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2661,(R Z7562 u110 110),Z2661,Z2661⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3860,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1113,(R (R Z5515 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6532 u64 64) u128 128),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u53 Z2809 53)⟩,⟨⟨Z387,(R (R Z4372 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5644 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u111 111),(R (R Z6931 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z680 78),Z4612,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1420 u32 32),Z5838,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2456 47),Z7243,(R u47 Z2456 47),(R u47 Z2456 47)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z913,(R (R Z5244 u32 32) u96 96),Z913,Z913⟩,⟨(R (R Z1603 u79 79) u96 96),Z6246,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2694,(R (R Z7672 u64 64) u128 128),Z2694,Z2694⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3884,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z5582,Z1146,Z1146⟩,⟨(R Z2052 u38 38),Z6634,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z4440 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1320,(R Z5724 u103 103),Z1320,Z1320⟩,⟨Z2268,Z6992,Z2268,Z2268⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z707 15),Z4683,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1453,Z6030,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7369 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩,⟨⟨Z964,Z5336,Z964,Z964⟩,⟨(R Z1762 u106 106),Z6326,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,(R (R Z7753 u64 64) u128 128),Z2716,Z2716⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R (R Z5345 u32 32) u96 96),Z970,Z970⟩,⟨Z1790,(R (R Z6348 u64 64) u128 128),Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4138 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1155,Z1155⟩,⟨(R u102 Z2070 102),Z6654,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2901⟩,⟨⟨(R Z490 u106 106),(R (R Z4446 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,(R Z5732 u103 103),Z1330,Z1330⟩,⟨Z2285,(R (R Z7021 u64 64) u128 128),Z2285,Z2285⟩,(R u121 Z3038 121)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z5060 u32 32) u96 96),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1473,Z6046,Z1473,Z1473⟩,⟨Z2560,Z7415,Z2560,Z2560⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5405,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u15 Z301 15),(R (R Z4263 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1189,(R (R Z5617 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2137,Z6716,Z2137,Z2137⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4516 u103 103) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5769 u106 106),Z1364,Z1364⟩,⟨Z2349,(R (R Z7094 u64 64) u128 128),Z2349,Z2349⟩,Z3093⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5126 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1531,Z6114,Z1531,Z1531⟩,⟨Z2623,Z7510,Z2623,Z2623⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5469 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6490 u64 64) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u117 (R u102 Z2782 102) 117)⟩,⟨⟨(R u4 Z353 4),(R Z4332 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1233 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,(R (R Z6900 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z611 15),(R Z4567 u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1389,Z5795,Z1389,Z1389⟩,⟨(R u47 Z2413 47),(R Z7184 u110 110),(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z888,Z5200,Z888,Z888⟩,⟨(R u15 Z1570 15),Z6188,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2668,Z7586,Z2668,Z2668⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z5520 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1978,Z6562,Z1978,Z1978⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R Z5649 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2242,(R Z6942 u110 110),Z2242,Z2242⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z689 78),Z4628,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1430,Z5962,Z1430,Z1430⟩,⟨Z2467,(R (R Z7277 u64 64) u128 128),Z2467,Z2467⟩,(R Z3259 u128 128)⟩,⟨⟨Z924,(R Z5269 u106 106),Z924,Z924⟩,⟨(R u65 Z1694 65),(R Z6278 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2701,Z7695,Z2701,Z2701⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5349 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1814 u103 103),Z6362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2731 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4202 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1162,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1162,Z1162⟩,⟨Z2076,(R (R Z6672 u64 64) u128 128),Z2076,Z2076⟩,Z2908⟩,⟨⟨Z517,(R (R Z4453 u32 32) u96 96),Z517,Z517⟩,⟨Z1336,(R Z5737 u103 103),Z1336,Z1336⟩,⟨(R Z2291 u106 106),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3052⟩,⟨⟨(R u15 Z716 15),(R (R Z5089 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨Z2585,(R (R Z7443 u64 64) u128 128),Z2585,Z2585⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5418 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6442,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4275 u106 106),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z6763 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z566 4),(R Z4532 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,(R Z5776 u106 106),Z1370,Z1370⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z7124 u110 110),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,(R Z3100 u128 128)⟩,⟨⟨Z811,(R Z5149 u106 106),Z811,Z811⟩,⟨(R u78 Z1543 78),Z6130,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2639,Z7526,Z2639,Z2639⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,Z5501,Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z6501,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z367 68),Z4346,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5637 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6909,Z2219,Z2219⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z633 78),(R Z4579 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,Z5816,Z1394,Z1394⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7195,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,(R Z3180 u64 64)⟩,⟨⟨Z897,(R (R (R Z5236 u32 32) u96 96) u103 103),Z897,Z897⟩,⟨Z1590,Z6210,Z1590,Z1590⟩,⟨Z2677,(R (R Z7617 u64 64) u128 128),Z2677,Z2677⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5547 u106 106),Z1126,Z1126⟩,⟨(R u47 Z1986 47),(R (R Z6597 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,(R (R Z5713 u103 103) u106 106),Z1310,Z1310⟩,⟨Z2254,Z6959,Z2254,Z2254⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z699 78),Z4655,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1442 u96 96),Z5982,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7299,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3331⟩,⟨⟨Z941,Z5285,Z941,Z941⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨Z2706,Z7713,Z2706,Z2706⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5368 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4220,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1176,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2914 57)⟩,⟨⟨Z543,(R (R Z4458 u32 32) u96 96),Z543,Z543⟩,⟨Z1340,(R Z5752 u103 103),Z1340,Z1340⟩,⟨Z2295,Z7042,Z2295,Z2295⟩,(R Z3074 u64 64)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1498,Z6082,Z1498,Z1498⟩,⟨Z2602,(R (R Z7473 u64 64) u128 128),Z2602,Z2602⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5435 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z6462,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z339 4),Z4298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,(R (R Z5625 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2154,(R (R Z6838 u64 64) u128 128),Z2154,Z2154⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z581 68),(R Z4543 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,(R Z5783 u106 106),Z1375,Z1375⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z7151 u64 64) u128 128),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3105⟩,⟨⟨(R u65 Z843 65),Z5165,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),Z6162,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,(R (R Z7556 u64 64) u128 128),Z2658,Z2658⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R (R Z5512 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u102 Z1963 102),(R Z6519 u110 110),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2806⟩,⟨⟨(R u68 Z377 68),Z4364,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6917,Z2230,Z2230⟩,(R u57 Z2955 57)⟩,⟨⟨Z645,Z4599,Z645,Z645⟩,⟨Z1410,Z5822,Z1410,Z1410⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z7226 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z905,(R (R Z5240 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z6232 u64 64) u128 128),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2689,(R (R Z7651 u64 64) u128 128),Z2689,Z2689⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,Z5563,Z1130,Z1130⟩,⟨Z2036,(R (R Z6626 u64 64) u128 128),Z2036,Z2036⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4437 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,(R Z5719 u103 103),Z1316,Z1316⟩,⟨Z2259,Z6985,Z2259,Z2259⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4668,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1446 u96 96),Z6006,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7342 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3352⟩,⟨⟨Z956,Z5309,Z956,Z956⟩,⟨(R Z1738 u38 38),Z6314,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2713,(R (R Z7732 u64 64) u128 128),Z2713,Z2713⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5378 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z6400 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u102 Z264 102),Z4240,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1180,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z4462 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R Z5762 u106 106),Z1347,Z1347⟩,⟨(R (R Z2342 u110 110) u111 111),Z7071,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5121 u32 32) u96 96),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1507,(R (R Z6100 u64 64) u128 128),Z1507,Z1507⟩,⟨Z2609,(R (R Z7488 u64 64) u128 128),Z2609,Z2609⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5439 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z6474,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4320 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2161,(R (R Z6873 u64 64) u128 128),Z2161,Z2161⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z589 68),(R Z4556 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1381,Z5789,Z1381,Z1381⟩,⟨(R u47 Z2409 47),(R (R Z7172 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z864,Z5182,Z864,Z864⟩,⟨Z1566,Z6178,Z1566,Z1566⟩,⟨Z2663,(R (R Z7566 u64 64) u128 128),Z2663,Z2663⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R (R Z5516 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u102 Z1973 102),Z6542,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5645 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u111 111),Z6934,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z681 78),Z4616,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1422,Z5839,Z1422,Z1422⟩,⟨(R u47 Z2458 47),(R (R Z7247 u64 64) u128 128),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3211⟩,⟨⟨Z914,(R (R Z5245 u32 32) u96 96),Z914,Z914⟩,⟨(R (R Z1604 u79 79) u96 96),Z6254,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2696,(R (R Z7677 u64 64) u128 128),Z2696,Z2696⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1150,Z5583,Z1150,Z1150⟩,⟨Z2055,(R Z6638 u110 110),Z2055,Z2055⟩,(R Z2881 u64 64)⟩,⟨⟨Z464,(R (R Z4441 u32 32) u96 96),Z464,Z464⟩,⟨Z1325,(R Z5725 u103 103),Z1325,Z1325⟩,⟨Z2273,(R (R Z7000 u64 64) u128 128),Z2273,Z2273⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z708 15),Z4704,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1469,Z6034,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7376 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩,⟨⟨Z966,(R (R (R Z5341 u32 32) u96 96) u103 103),Z966,Z966⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨Z2717,(R (R Z7758 u64 64) u128 128),Z2717,Z2717⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5346 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,Z6350,Z1799,Z1799⟩,⟨(R u53 Z2725 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4140 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1157,Z1157⟩,⟨(R u102 Z2071 102),(R Z6658 u110 110),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2904⟩,⟨⟨Z493,(R (R Z4448 u32 32) u96 96),Z493,Z493⟩,⟨Z1331,(R Z5733 u103 103),Z1331,Z1331⟩,⟨Z2287,(R (R Z7026 u64 64) u128 128),Z2287,Z2287⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z713 15),Z5064,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1476,Z6052,Z1476,Z1476⟩,⟨Z2576,(R (R Z7422 u64 64) u128 128),Z2576,Z2576⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5409,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z6424,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2747 117)⟩,⟨⟨Z304,(R (R Z4264 u32 32) u96 96),Z304,Z304⟩,⟨Z1192,(R (R Z5618 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2138,Z6719,Z2138,Z2138⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z561 4),(R Z4520 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,(R Z5771 u106 106),Z1365,Z1365⟩,⟨Z2351,Z7096,Z2351,Z2351⟩,Z3094⟩,⟨⟨(R u78 Z797 78),(R Z5139 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1532 78),Z6118,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2632,(R (R Z7511 u64 64) u128 128),Z2632,Z2632⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z5477,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6491 u64 64) u128 128),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z361 68),Z4338,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1234 u96 96),(R (R Z5634 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u47 Z2207 47),Z6902,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u15 Z615 15),(R Z4570 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1390,Z5800,Z1390,Z1390⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z7187 u64 64) u128 128),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3158⟩,⟨⟨Z892,(R (R Z5209 u32 32) u96 96),Z892,Z892⟩,⟨Z1571,Z6194,Z1571,Z1571⟩,⟨Z2670,(R (R Z7587 u64 64) u128 128),Z2670,Z2670⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R Z5536 u103 103),Z1123,Z1123⟩,⟨(R u47 Z1979 47),Z6564,(R u47 Z1979 47),(R u47 Z1979 47)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R Z5650 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2243,Z6944,Z2243,Z2243⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z690 78),Z4644,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1435,Z5966,Z1435,Z1435⟩,⟨Z2469,(R (R Z7282 u64 64) u128 128),Z2469,Z2469⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z935,(R Z5270 u106 106),Z935,Z935⟩,⟨(R u65 Z1698 65),Z6286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,(R (R Z7696 u64 64) u128 128),Z2703,Z2703⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5350 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6364,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,(R (R Z4204 u32 32) u96 96),Z225,Z225⟩,⟨Z1163,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1163,Z1163⟩,⟨(R Z2081 u103 103),(R Z6673 u110 110),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R Z2909 u128 128)⟩,⟨⟨Z535,(R (R Z4454 u32 32) u96 96),Z535,Z535⟩,⟨Z1337,(R Z5738 u103 103),Z1337,Z1337⟩,⟨(R Z2292 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3061⟩,⟨⟨(R u15 Z717 15),Z5096,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1495,Z6076,Z1495,Z1495⟩,⟨Z2598,Z7444,Z2598,Z2598⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4276 u106 106),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1205,(R (R Z5622 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2147,Z6781,Z2147,Z2147⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z574 68),(R Z4536 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,(R Z5777 u106 106),Z1372,Z1372⟩,⟨(R u47 Z2402 47),(R (R Z7127 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z5150 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z6142,Z1544,Z1544⟩,⟨Z2646,(R (R Z7530 u64 64) u128 128),Z2646,Z2646⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,Z5504,Z1088,Z1088⟩,⟨(R u102 Z1951 102),Z6508,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u117 (R u102 Z2787 102) 117)⟩,⟨⟨(R u68 Z371 68),Z4348,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R Z5638 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6910,Z2223,Z2223⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z634 78),(R Z4584 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,Z5817,Z1398,Z1398⟩,⟨(R u47 Z2418 47),(R Z7198 u110 110),(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R Z3181 u64 64)⟩,⟨⟨Z899,(R (R (R Z5237 u32 32) u96 96) u106 106),Z899,Z899⟩,⟨Z1592,Z6214,Z1592,Z1592⟩,⟨Z2680,(R (R (R Z7629 u64 64) u110 110) u128 128),Z2680,Z2680⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,Z5555,Z1127,Z1127⟩,⟨Z1990,(R (R Z6600 u64 64) u128 128),Z1990,Z1990⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4433 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R (R Z5714 u103 103) u106 106),Z1311,Z1311⟩,⟨Z2255,Z6963,Z2255,Z2255⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4656,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1443 u96 96),Z5990,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7303 u110 110),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3337⟩,⟨⟨Z945,Z5287,Z945,Z945⟩,⟨Z1726,Z6302,Z1726,Z1726⟩,⟨Z2707,(R (R Z7717 u64 64) u128 128),Z2707,Z2707⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5371 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z6386 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4221,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1177,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z544 u79 79),(R (R Z4459 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,(R Z5753 u106 106),Z1341,Z1341⟩,⟨(R u47 Z2299 47),(R (R Z7052 u64 64) u128 128),(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z5118 u32 32) u96 96),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1499,(R Z6086 u110 110),Z1499,Z1499⟩,⟨Z2606,(R (R Z7478 u64 64) u128 128),Z2606,Z2606⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5436 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z6466,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z340 4),Z4303,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1218,(R (R Z5626 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2157,(R (R Z6847 u64 64) u128 128),Z2157,Z2157⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z583 68),(R Z4548 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1376,(R Z5784 u106 106),Z1376,Z1376⟩,⟨(R u47 Z2406 47),(R (R Z7162 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z845 65),Z5170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,(R (R Z6166 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2659,Z7559,Z2659,Z2659⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,(R (R Z5513 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u102 Z1966 102),(R (R Z6529 u64 64) u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z378 68),Z4368,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6924,Z2235,Z2235⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z651 u79 79),Z4600,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1415 u32 32),Z5834,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,(R (R Z7237 u64 64) u128 128),Z2454,Z2454⟩,(R Z3206 u128 128)⟩,⟨⟨Z908,(R (R Z5241 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1601 u96 96),Z6234,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2692,(R (R Z7659 u64 64) u128 128),Z2692,Z2692⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,Z5564,Z1134,Z1134⟩,⟨Z2038,(R (R Z6628 u64 64) u128 128),Z2038,Z2038⟩,Z2859⟩,⟨⟨Z436,(R (R Z4438 u32 32) u96 96),Z436,Z436⟩,⟨Z1317,(R Z5720 u103 103),Z1317,Z1317⟩,⟨Z2264,Z6986,Z2264,Z2264⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4674,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨Z2507,(R (R Z7352 u64 64) u128 128),Z2507,Z2507⟩,Z3353⟩,⟨⟨Z958,(R (R Z5327 u32 32) u96 96),Z958,Z958⟩,⟨(R u102 Z1744 102),Z6318,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2714,(R (R Z7740 u64 64) u128 128),Z2714,Z2714⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z5379 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z6402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4243,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1181,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1181,Z1181⟩,⟨(R u121 Z2126 121),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z4464 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R Z5763 u106 106),Z1349,Z1349⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7078 u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3086⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5123 u32 32) u96 96),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1509,Z6102,Z1509,Z1509⟩,⟨Z2610,Z7490,Z2610,Z2610⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5441 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z6478 u110 110),Z1871,Z1871⟩,(R u53 Z2762 53)⟩,⟨⟨(R u4 Z347 4),(R Z4326 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1230 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R (R Z6877 u64 64) u128 128),Z2189,Z2189⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z590 68),(R Z4560 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1384,Z5790,Z1384,Z1384⟩,⟨(R u47 (R u15 Z2410 15) 47),Z7173,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z882,Z5183,Z882,Z882⟩,⟨(R u15 Z1567 15),Z6182,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2665,(R (R Z7577 u64 64) u128 128),Z2665,Z2665⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,(R (R Z5517 u32 32) u96 96),Z1115,Z1115⟩,⟨(R (R u102 Z1974 102) u110 110),Z6544,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5646 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6935,Z2239,Z2239⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z683 78),Z4620,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1423,Z5843,Z1423,Z1423⟩,⟨(R u47 Z2459 47),(R (R Z7256 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z915,(R (R Z5246 u32 32) u96 96),Z915,Z915⟩,⟨(R u1 Z1663 1),Z6266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2697,(R (R Z7681 u64 64) u128 128),Z2697,Z2697⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3915,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1151,Z1151⟩,⟨(R Z2056 u38 38),Z6646,(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z2882⟩,⟨⟨(R Z466 u14 14),(R (R Z4442 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1326,(R Z5728 u103 103),Z1326,Z1326⟩,⟨Z2274,(R (R Z7008 u64 64) u128 128),Z2274,Z2274⟩,(R u121 Z3029 121)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4724,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1470,Z6036,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩,⟨⟨Z967,(R (R (R Z5342 u32 32) u96 96) u106 106),Z967,Z967⟩,⟨Z1771,(R Z6334 u110 110),Z1771,Z1771⟩,⟨Z2718,(R (R Z7762 u64 64) u128 128),Z2718,Z2718⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z5347 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z6354,Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4166,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1160,Z1160⟩,⟨(R u102 Z2072 102),Z6666,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u15 Z499 15),(R (R Z4450 u32 32) u96 96),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1334,(R Z5734 u103 103),Z1334,Z1334⟩,⟨(R Z2289 u106 106),(R Z7027 u110 110),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5075 u32 32) u96 96),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1479,Z6054,Z1479,Z1479⟩,⟨Z2581,(R (R Z7433 u64 64) u128 128),Z2581,Z2581⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R u68 Z1013 68),Z5412,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z328 u79 79),(R Z4272 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1195,(R (R Z5619 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2140,(R (R Z6730 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z563 4),(R Z4524 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R Z5774 u106 106),Z1367,Z1367⟩,⟨Z2354,Z7098,Z2354,Z2354⟩,Z3098⟩,⟨⟨(R u78 Z799 78),(R Z5144 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1534 78),Z6122,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2634,Z7517,Z2634,Z2634⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5484,Z1076,Z1076⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6492 u64 64) u128 128),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z365 68),Z4340,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R (R Z5635 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2213,Z6904,Z2213,Z2213⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z631 78),(R Z4572 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,Z5801,Z1391,Z1391⟩,⟨(R u47 Z2415 47),Z7191,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3178⟩,⟨⟨Z894,(R Z5211 u103 103),Z894,Z894⟩,⟨(R u15 Z1572 15),Z6206,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2671,(R (R Z7596 u64 64) u128 128),Z2671,Z2671⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R Z5538 u103 103),Z1124,Z1124⟩,⟨(R u47 Z1982 47),(R (R Z6566 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R Z5651 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2245,(R (R Z6945 u64 64) u128 128),Z2245,Z2245⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z692 78),Z4648,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1436,Z5974,Z1436,Z1436⟩,⟨Z2472,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2472,Z2472⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z938,(R Z5275 u106 106),Z938,Z938⟩,⟨(R u65 Z1700 65),(R (R Z6292 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R (R Z7704 u64 64) u128 128),Z2704,Z2704⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z5351 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1816 u103 103),Z6374,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2735 53),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,(R Z4212 u103 103),Z228,Z228⟩,⟨Z1164,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1164,Z1164⟩,⟨Z2083,(R Z6674 u110 110),Z2083,Z2083⟩,(R Z2910 u128 128)⟩,⟨⟨(R Z540 u79 79),(R (R Z4456 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1338,(R Z5745 u103 103),Z1338,Z1338⟩,⟨Z2293,Z7037,Z2293,Z2293⟩,Z3072⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5102 u32 32) u96 96),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨Z2600,(R (R Z7452 u64 64) u128 128),Z2600,Z2600⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R (R Z6448 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2752 117)⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨(R Z1207 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2149,(R (R Z6805 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z577 68),(R Z4538 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1373,(R Z5779 u106 106),Z1373,Z1373⟩,⟨(R u47 Z2403 47),(R (R Z7136 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z817 1),(R Z5155 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u78 Z1545 78),Z6150,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2648,(R (R Z7538 u64 64) u128 128),Z2648,Z2648⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1090,Z1090⟩,⟨(R u102 Z1954 102),(R Z6517 u110 110),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z372 68),Z4350,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1265 121),(R (R Z5639 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z6913 u110 110),Z2224,Z2224⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z635 78),Z4592,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1403,Z5818,Z1403,Z1403⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7200,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3183⟩,⟨⟨Z901,(R (R Z5238 u32 32) u96 96),Z901,Z901⟩,⟨Z1594,(R Z6218 u110 110),Z1594,Z1594⟩,⟨Z2681,(R (R Z7632 u64 64) u128 128),Z2681,Z2681⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,Z5560,Z1128,Z1128⟩,⟨(R u47 Z1995 47),Z6602,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R (R Z5715 u103 103) u106 106),Z1313,Z1313⟩,⟨Z2256,(R (R Z6970 u64 64) u128 128),Z2256,Z2256⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4657,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1444,Z5994,Z1444,Z1444⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z7306 u64 64) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3341⟩,⟨⟨Z950,Z5290,Z950,Z950⟩,⟨(R Z1734 u38 38),Z6306,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2709,(R (R Z7726 u64 64) u128 128),Z2709,Z2709⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z5374 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z6394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4223,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1178,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R Z6694 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z545 u79 79),(R (R Z4460 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1343,(R Z5755 u106 106),Z1343,Z1343⟩,⟨(R u47 Z2306 47),Z7053,(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3076⟩,⟨⟨(R u15 Z722 15),(R (R Z5119 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1500,Z6094,Z1500,Z1500⟩,⟨Z2607,(R (R Z7482 u64 64) u128 128),Z2607,Z2607⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5437 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z6468,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z341 4),Z4314,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1221,(R (R Z5627 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2159,(R (R Z6855 u64 64) u128 128),Z2159,Z2159⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z586 68),(R Z4552 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,(R Z5785 u106 106),Z1377,Z1377⟩,⟨(R u47 Z2407 47),(R (R Z7166 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z851 65),Z5176,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R (R Z6168 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2660,(R (R Z7560 u64 64) u128 128),Z2660,Z2660⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R (R Z5514 u32 32) u96 96),Z1103,Z1103⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6530 u64 64) u128 128),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z379 68),(R (R Z4370 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1274 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u111 111),(R Z6928 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z679 78),Z4604,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1419 u32 32),Z5837,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2455 47),Z7241,(R u47 Z2455 47),(R u47 Z2455 47)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z911,(R (R Z5243 u32 32) u96 96),Z911,Z911⟩,⟨(R (R Z1602 u79 79) u96 96),Z6238,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2693,(R (R Z7666 u64 64) u128 128),Z2693,Z2693⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,Z5576,Z1135,Z1135⟩,⟨Z2040,Z6630,Z2040,Z2040⟩,Z2878⟩,⟨⟨(R Z461 u14 14),(R (R Z4439 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,(R Z5723 u103 103),Z1319,Z1319⟩,⟨Z2267,(R (R Z6991 u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z3026 121)⟩,⟨⟨(R u15 Z706 15),Z4676,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1450,(R (R Z6028 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7361 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩,⟨⟨Z961,(R Z5329 u103 103),Z961,Z961⟩,⟨(R u102 Z1750 102),Z6322,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2715,(R (R Z7747 u64 64) u128 128),Z2715,Z2715⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z5380 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6412,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4254,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1182,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z4466 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1358,(R Z5765 u106 106),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7081 u64 64) u128 128),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3088⟩,⟨⟨(R u15 Z726 15),(R (R Z5124 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1518,Z6106,Z1518,Z1518⟩,⟨Z2611,Z7492,Z2611,Z2611⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5442 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z6486,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u4 Z351 4),(R Z4328 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1231,(R (R Z5631 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u47 Z2194 47),(R (R Z6883 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z592 68),(R Z4564 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1386,Z5792,Z1386,Z1386⟩,⟨(R u47 (R u15 Z2411 15) 47),Z7180,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z885,(R (R Z5195 u32 32) u96 96),Z885,Z885⟩,⟨Z1568,Z6184,Z1568,Z1568⟩,⟨Z2666,Z7579,Z2666,Z2666⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,(R (R Z5518 u32 32) u96 96),Z1116,Z1116⟩,⟨(R (R u102 Z1975 102) u110 110),Z6550,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R (R Z5647 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),Z6936,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z684 78),Z4624,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1424,Z5852,Z1424,Z1424⟩,⟨(R u47 Z2461 47),(R (R Z7264 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3255⟩,⟨⟨Z916,(R Z5263 u103 103),Z916,Z916⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,(R (R (R Z7684 u64 64) u110 110) u128 128),Z2698,Z2698⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3935 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1153,Z1153⟩,⟨(R u102 Z2067 102),(R (R Z6650 u64 64) u128 128),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R Z4444 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5730 u103 103),Z1328,Z1328⟩,⟨Z2276,(R (R Z7015 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z710 15),Z4727,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1471,Z6038,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3375⟩,⟨⟨Z968,(R (R Z5343 u32 32) u96 96),Z968,Z968⟩,⟨Z1782,Z6342,Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23949 ok23949)
