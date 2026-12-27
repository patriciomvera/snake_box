import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 118759067353120) (lf 90117)) (node (lf 7046766631) (lf 1080983766396960858) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 8486484160886587736122) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 124809066610724) (lf 909387) (lf 909387))) (node (node (lf 1253521) (lf 3375461) (lf 140751985229862) (lf 1253521)) (node (lf 61027123601455) (lf 810742497637990444) (lf 61027123601455) (lf 61027123601455)) (node (lf 13624729743) (lf 1035947767908483156) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363505) (lf 1022439174357893188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3422724115) (lf 94566926450732) (lf 140752387293246) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 7527109347266800336942) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 1144052852273938532) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089207) (lf 972858892902105102) (lf 2089207) (lf 2089207))) (node (node (lf 12684845197) (lf 1080966174076698682) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 8043699249423435006004) (lf 12685107373) (lf 12685107373)) (node (lf 2089183) (lf 1044959918052671508) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 8560136008302017871892) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3309885) (lf 118761215098912) (lf 1138823)) (node (lf 15637881001) (lf 9060679780) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 9372026955618059157562) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 846773493613166640) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3285391) (lf 1153035865627951152) (lf 11476770955)) (node (lf 1071953480082833550) (lf 8043699245025388494892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843418129) (lf 1144046255204073556) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 124809335472220) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 963865986695086126) (lf 1153042464174211142) (lf 12147925139)) (node (lf 16577405079) (lf 918829989548884014) (lf 16577405079) (lf 16577405079)) (node (lf 51133398278219) (lf 124803965255692) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089211) (lf 972874286065123342) (lf 2089211) (lf 2089211))) (node (node (lf 14966513807) (lf 1035940073407561804) (lf 14966513807) (lf 14966513807)) (node (lf 17248526513) (lf 963869284357554228) (lf 17248526513) (lf 17248526513)) (node (lf 59930430971941) (lf 1044959918186889238) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195157) (lf 8117306065240637866006) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3342663) (lf 8560118002699601379364) (lf 1155205)) (node (lf 6862972516324592599178) (lf 131949449314309) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 963882478497087564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 124809066774584) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758734477) (lf 3449251) (lf 140751985377336) (lf 13758734477)) (node (lf 11879686313) (lf 9298122878036193493036) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 1035945570093285462) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 140754334498910) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 918833288956182580) (lf 1153049062720471132) (lf 3825410071)) (node (lf 1515673) (lf 981880382990008366) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029609626) (lf 1022439170599796748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 1153030365788028942) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 8926298196) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 9371981916323250487348) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 124805710135328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 999917874599149590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204805) (lf 3359063) (lf 1153042461892509732) (lf 204805)) (node (lf 130304007577765) (lf 139647037456504) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 9298194953222417596492) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 999902478013808700) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 3473791) (lf 1044953873423073340) (lf 2214731789)) (node (lf 1532083) (lf 9371981911925203976236) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509764628) (lf 9298194960918998990938) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566549) (lf 7231862344203410636812) (lf 8389566549) (lf 8389566549))) (node (node (lf 1270064576834265106) (lf 1144013270325116980) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1126003273486385306) (lf 9298239972726016966702) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353243) (lf 124804502126612) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 828743699054985236) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 117656670470230) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 963872580610719802) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807456308923179341512744) (lf 124809334456352) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375405) (lf 990910675612827674) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286727) (lf 3309881) (lf 118759604289568) (lf 286727)) (node (lf 3825606697) (lf 119855828107354) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9371927876426256826426) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 3506533) (lf 1153022671488221232) (lf 1646745)) (node (lf 61026049777679) (lf 9371756731943835041836) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1144034160575987796) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347121) (lf 1022438074980466758) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 990910678431400004) (lf 10134659219)) (node (lf 134702859493557) (lf 837765194913890350) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 1135033558257041510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 1153003977508569102) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832279693) (lf 1135009369000722437) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 6241787937) (lf 137998775877654) (lf 6241787937) (lf 6241787937)) (node (lf 3178765) (lf 990910675210174484) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3547567) (lf 127557845188640) (lf 1204363)) (node (lf 3959808043) (lf 139646433263621) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 963882476215369804) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1022431476434206768) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8191345257408394657840) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 9371864818334892130348) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432137) (lf 981902373222563926) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 138003609223262) (lf 974947) (lf 974947))) (node (node (lf 1252013892092182534) (lf 95666437914670) (lf 1044953874765250640) (lf 1252013892092182534)) (node (lf 135252279705766) (lf 981880382318870574) (lf 135252279705766) (lf 135252279705766)) (node (lf 50033349713947) (lf 1022413881831981068) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 972878684111699982) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14899429518) (lf 1080976068271767559) (lf 14899429518) (lf 14899429518)) (node (lf 17181409456) (lf 8486484157588052852788) (lf 17181409456) (lf 17181409456)) (node (lf 107598678076771388835266596) (lf 1022420479841370138) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 7674674279463350894614) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3457357) (lf 8117414159328276348964) (lf 1105927)) (node (lf 26941055082509) (lf 1135039055815114757) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 8486484170782192386124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 1044959920468590648) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 990895278289043516) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 8855419034664868462636) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 9298239994716249522262) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 972855594232954892) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 981883683739484212) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 9298140893534214635566) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869909) (lf 124804099473422) (lf 6241869909) (lf 6241869909)) (node (lf 69826975096895) (lf 990910674807521294) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 55528894308389) (lf 131950321729620) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1135006070466347060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 138001057775648) (lf 1908841) (lf 1908841)) (node (lf 3359011) (lf 1153049058022850582) (lf 3359011) (lf 3359011)))) (node (node (node (lf 335897) (lf 3359067) (lf 1153018272770555942) (lf 335897)) (node (lf 130303739076749) (lf 1144052852877934716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 9372026965513663807564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 140750105632828) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 783720902088310828) (lf 1153043563014766652) (lf 5436088337)) (node (lf 12550824083) (lf 1135001672419835948) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 9372026973210245202010) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1153018271025725452) (lf 7852433461) (lf 7852433461))) (node (node (lf 1532059) (lf 918836587625283642) (lf 1532059) (lf 1532059)) (node (lf 33539064504365) (lf 9372080992216517935150) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087639) (lf 1022413882368851988) (lf 6376087639) (lf 6376087639)) (node (lf 141304291885296) (lf 6936714443421567451156) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10847144907794660253702) (lf 1080981567239487574) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503794375) (lf 1080966172667183162) (lf 15503794375) (lf 15503794375)) (node (lf 131957033582792) (lf 127558583386144) (lf 131957033582792) (lf 131957033582792)) (node (lf 3522861) (lf 1153049058291286042) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 891820483057057824) (lf 548875)) (node (lf 11879653543) (lf 1144034161180262490) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1135009369001066554) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1022424878693253158) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3424615) (lf 140749300023344) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 8043618180232095678508) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074081079438) (lf 138546787418196) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132506789224625) (lf 138003206504528) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 810743599498428462) (lf 8191345268403510935620) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 9297996778346138517550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564376776) (lf 1144046255204139120) (lf 14564376776) (lf 14564376776)) (node (lf 13872496543863466164280) (lf 118756785520654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120956615032972) (lf 1144016568860000314) (lf 120956615032972) (lf 120956615032972)) (node (lf 12685058221) (lf 98962758074420) (lf 12685058221) (lf 12685058221)) (node (lf 193520221159456) (lf 1022420479572934678) (lf 193520221159456) (lf 193520221159456)) (node (lf 3293453) (lf 1153049057888632852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3260741) (lf 140752387293216) (lf 1597587)) (node (lf 11611234467) (lf 1080990363332509798) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1080976068271833164) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 1022439173015715888) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 972880885953560632) (lf 9887797105876965343236)) (node (lf 11216124826914795126800) (lf 1080958476085788716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 9298140915524447191126) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 17181638779) (lf 811059) (lf 811059))) (node (node (lf 14429659287) (lf 95666438078510) (lf 1153049061915164752) (lf 14429659287)) (node (lf 135251876954262) (lf 1135002771931168814) (lf 135251876954262) (lf 135251876954262)) (node (lf 104576584816600607743361050) (lf 124803965501452) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050138345532) (lf 118756785766414) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 9371927873127721943092) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65427989127239) (lf 118757591375898) (lf 65427989127239) (lf 65427989127239)) (node (lf 3277079) (lf 1153024868766679062) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3244369) (lf 972885282657959972) (lf 581639)) (node (lf 90673421184014633310388236) (lf 1144046255204073477) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 9371927886321861476428) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 891816086956720188) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3441021) (lf 1153029269363392572) (lf 11745222795)) (node (lf 1466419) (lf 1035922479141126188) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9372081014206750490710) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1153002877862707212) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 98964099989509) (lf 14563877013) (lf 14563877013)) (node (lf 32439015923739) (lf 95665565499438) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 846754801915494414) (lf 68725718605909) (lf 68725718605909)) (node (lf 14093884496544365527102) (lf 1153042460416114702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 138547391594580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 7896125300132025040954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642343) (lf 15234220064) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 1153018271965249562) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3490139) (lf 972885282792177702) (lf 1187975)) (node (lf 8707709976289488486540) (lf 8043564137036567134252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989003) (lf 981902372551442516) (lf 14966989003) (lf 14966989003)) (node (lf 62129454063665) (lf 15235481662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 918828890909671468) (lf 118761215098942) (lf 14026940559)) (node (lf 29140480991253) (lf 7527082325669036064814) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 1080990361923141732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523817079) (lf 972891878117212172) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111115) (lf 981886982274367546) (lf 14698111115) (lf 14698111115)) (node (lf 1423171021246464044) (lf 837768493448773684) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14967070935) (lf 1022424877485293588) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 1153011674492731412) (lf 3260675) (lf 3260675))) (node (node (lf 11745419427) (lf 1144031962022789206) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 8043744288718243676218) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 1022408385884373028) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178801) (lf 891802890870751264) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3178813) (lf 1044942872669356064) (lf 1138821)) (node (lf 12416524453) (lf 131950321729636) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 9298194943326812946490) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056431) (lf 1022438072832983078) (lf 2056431) (lf 2056431))) (node (node (lf 2885902347) (lf 3359083) (lf 8560181059691454447664) (lf 2885902347)) (node (lf 96218744414351) (lf 9297996777246626889772) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1135033558256894036) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1044959922079203408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46732801155093) (lf 837765197262700590) (lf 990910678565617734) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 8043699246124900122670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 1022395190134030348) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 972868788506902542) (lf 1040507) (lf 1040507))) (node (node (lf 120958896734348) (lf 112155823800327) (lf 120958896734348) (lf 120958896734348)) (node (lf 69823216705583) (lf 1144013269855010868) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 1130517865746268182) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 118757322391574) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3211591) (lf 6936768495413189017636) (lf 106501)) (node (lf 12550791339) (lf 1135033558861054054) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 8043744298613848326220) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 1022420481854636088) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 3252619) (lf 8117450199120411656248) (lf 13758472331)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 117655798054998) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1044959922884509788) (lf 2056437) (lf 2056437))) (node (node (lf 1761431) (lf 1144009971790233646) (lf 140752388292702) (lf 1761431)) (node (lf 1405154423310975000) (lf 8855401021365870575662) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733439131) (lf 1130517865075179532) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 8560172033800502018062) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013838499) (lf 1144026463994478599) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1144013269855141940) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 8117459187627968741398) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3391829) (lf 990910676283916324) (lf 1630343)) (node (lf 97318390292621) (lf 138547391594616) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1135019264605716556) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 118759873077308) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 3359103) (lf 8117504244514963456060) (lf 1140973581)) (node (lf 1482931) (lf 1144008871808630828) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 1135026961187111002) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131109) (lf 882782497342226444) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707987) (lf 1135006070465789957) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 1035923579860729902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369933) (lf 124809066430478) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118619886) (lf 6789077440436839301140) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 774711505958748292) (lf 139646433132551) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 138002668584992) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 1153029267081691162) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3408225) (lf 8560226090190170095654) (lf 1187973)) (node (lf 34637904994347) (lf 7527082324569524437036) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040845521) (lf 117655797940308) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488242360368) (lf 1022425980218163268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936845489248256140) (lf 94566926286892) (lf 122060286967870) (lf 936845489248256140)) (node (lf 64325255864341) (lf 8855247898978539700270) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653084887) (lf 1135039055815114852) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 140751985016844) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 1035930177802911802) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 9297996781644673400884) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 124809066479636) (lf 1827035) (lf 1827035)) (node (lf 3514795) (lf 8191183112428646236180) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 119855827943514) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 963872582892437562) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003)) (node (lf 3309873) (lf 936839987327189024) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 999895880608120864) (lf 155653)) (node (lf 3288670245) (lf 119854821228549) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 8855419042361449857082) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022438072698765348) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 3391845) (lf 1153042462026727462) (lf 1384593)) (node (lf 25841409253391) (lf 8855247897879028072492) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966939791) (lf 1080983764853276756) (lf 14966939791) (lf 14966939791)) (node (lf 132507191877809) (lf 1044959921273897028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570207763) (lf 1135001673023848492) (lf 140753058463806) (lf 5570207763)) (node (lf 101716973740181) (lf 837765193840148526) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1080990362460094566) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1153002877996924942) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328845) (lf 1080966172666970119) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 918833286741590068) (lf 16980091067) (lf 16980091067)) (node (lf 6376104017) (lf 140752723279892) (lf 6376104017) (lf 6376104017)) (node (lf 3260681) (lf 1153024868632461332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3162431) (lf 140751447654432) (lf 1204359)) (node (lf 1400875) (lf 138546787418117) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1135009369001230394) (lf 1679563) (lf 1679563)) (node (lf 2056395) (lf 1022420481317765168) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3375473) (lf 990910677089222704) (lf 13624254603)) (node (lf 1071952929991475342) (lf 918828888695078956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583965257) (lf 138546787582036) (lf 7583965257) (lf 7583965257)) (node (lf 958563) (lf 138003475005532) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 963865986829303854) (lf 1153049061244076102) (lf 12147957909)) (node (lf 12013854871) (lf 9298077843139431333934) (lf 12013854871) (lf 12013854871)) (node (lf 51133398278171) (lf 137998104789004) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056411) (lf 8117360104038119899150) (lf 2056411) (lf 2056411))) (node (node (lf 10335993998) (lf 1035940073541779532) (lf 10335993998) (lf 10335993998)) (node (lf 17248493745) (lf 9298122882434240004148) (lf 17248493745) (lf 17248493745)) (node (lf 57731139018789) (lf 124804904779802) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 1153011674626949142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1153022670682914852) (lf 1220741)) (node (lf 1417261) (lf 131950321795184) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 9298122895628379537484) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 138003206307896) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 8191345261806441168952) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 9371909854331165917228) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 9298194958719975735382) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 140753059471464) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 918833285130780679) (lf 1153049062854688862) (lf 2214797333)) (node (lf 12416622761) (lf 8486484154289517969454) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 1130525561656688652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 972891878251429902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528357404707) (lf 9060515924) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 1080962874669400116) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 124806381305888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277089) (lf 140751985098774) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3408215) (lf 6789194543922755797030) (lf 204817)) (node (lf 103915728511117) (lf 1144052852273938437) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 9371981929517390020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958119) (lf 1130525564877914172) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 3506559) (lf 140751985410108) (lf 3288473613)) (node (lf 1466531) (lf 1080958476622889004) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 9371981937213971415130) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1153011673955860492) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270064576834265098) (lf 1144013269854748679) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224218816401005428890) (lf 9372026949020989390894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 137998641659924) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 846758097832902676) (lf 17249067261) (lf 17249067261))) (node (node (lf 10846892702916925472774) (lf 117656804687958) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12027736550504384708614) (lf 981886979388637242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487591464) (lf 138003473989664) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391789) (lf 999917874867585050) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3326265) (lf 118759872757792) (lf 548871)) (node (lf 7046832169) (lf 1135026961791287386) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1035930175722520634) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1022418281623388198) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3539301) (lf 972880885416689712) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 7527109346167288709164) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845455) (lf 126450683117652) (lf 16040845455) (lf 16040845455)) (node (lf 132507057660081) (lf 1044959921408114758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 1144008871808172039) (lf 999917877686157380) (lf 10403094675)) (node (lf 101716973625493) (lf 8486340039101441851438) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1144040757646000230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583272) (lf 1153006176531857422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14832607381) (lf 1135009369605242938) (lf 14832607381) (lf 14832607381)) (node (lf 1548461) (lf 9371864822732938641460) (lf 1548461) (lf 1548461)) (node (lf 193520355475536) (lf 1022413882503069718) (lf 193520355475536) (lf 193520355475536)) (node (lf 3195149) (lf 999917874464931860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3359043) (lf 17181638688) (lf 1335435)) (node (lf 3959775267) (lf 139646903238756) (lf 3959775267) (lf 3959775267)) (node (lf 1663171) (lf 981896874993287244) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 124809066709040) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3482023) (lf 1153042462697816112) (lf 1155085)) (node (lf 62125695672337) (lf 963864884029325356) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 8486484176279750525014) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 127558584303720) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 95664222879751) (lf 140751985573968) (lf 10256777027746147745798)) (node (lf 135252279705750) (lf 95664223191086) (lf 135252279705750) (lf 135252279705750)) (node (lf 104576584825608357357961290) (lf 1022418279878557708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675347548) (lf 1153022669206519822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14899396750) (lf 1080976069815566412) (lf 14899396750) (lf 14899396750)) (node (lf 17181376688) (lf 8855419039062914973748) (lf 17181376688) (lf 17181376688)) (node (lf 1892455) (lf 1022424877887946778) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 972878684648570902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3490125) (lf 8191201135623248773156) (lf 122887)) (node (lf 33538393350157) (lf 1135039056419192944) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 8855419052257054507084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 140752723574840) (lf 1957999) (lf 1957999))) (node (node (lf 1215997189231337478) (lf 3375485) (lf 140750105329724) (lf 1215997189231337478)) (node (lf 16174686377) (lf 981879284820557868) (lf 16174686377) (lf 16174686377)) (node (lf 14430134467) (lf 9372026971011221946454) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1152999579327774732) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 98964972798004) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487963) (lf 9371927869829187059758) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869901) (lf 1022407284896333838) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902529118) (lf 999917874062278670) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894341157) (lf 131950455947348) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1144013269855305780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 103360737280032) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457315) (lf 118757590827034) (lf 3457315) (lf 3457315)))) (node (node (node (lf 598041) (lf 3391835) (lf 8560118003799113007142) (lf 598041)) (node (lf 6936768500368374268044) (lf 7527055302971760164908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1135019264605880396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 140752723607612) (lf 1958063) (lf 1958063))) (node (node (lf 5436219409) (lf 810742499852582956) (lf 140750642249790) (lf 5436219409)) (node (lf 1482805) (lf 1144008871808794668) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 1135026961187274842) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549813) (lf 972880883000770572) (lf 16980549813) (lf 16980549813))) (node (node (lf 1794203) (lf 102263507550266) (lf 1794203) (lf 1794203)) (node (lf 68723570860085) (lf 837768492375031860) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604059) (lf 1022418280415428628) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))) (node (node (lf 11342766243) (lf 117656670634070) (lf 11342766243) (lf 11342766243)) (node (lf 127008023060679) (lf 102262635135034) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582760) (lf 138004279394336) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359023) (lf 828752495148040224) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 936856480001851424) (lf 286739)) (node (lf 12416524455) (lf 126452763508836) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1144016568390025274) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1022425978204897318) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3457383) (lf 7305793455477668479024) (lf 1812045835)) (node (lf 97318524510351) (lf 837764095402262572) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 139646433263700) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419117745) (lf 1022438075651555408) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7748434236364146507923) (lf 837765192095219717) (lf 1153042464039993412) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9371783754641110941742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 9372081028500401651824) (lf 119311374549144) (lf 119311374549144)) (node (lf 1693419988264484920) (lf 140747018076174) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 120958896783508) (lf 1144016568994218042) (lf 120958896783508) (lf 120958896783508)) (node (lf 139100905971885) (lf 1080962874132299828) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 1153006177068728342) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3293509) (lf 140753058463776) (lf 1597603)) (node (lf 12550774955) (lf 1080990363466727526) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 112158239785036) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 1044959919931719728) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 8560136028093227171896) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 94566053740588) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 9371927891819419615318) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 17181925592) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 95666572296238) (lf 999920078051590236) (lf 14429659287)) (node (lf 1515577) (lf 1144009971320127534) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 1022424876948422668) (lf 122610379350227) (lf 122610379350227)) (node (lf 114852565098911132447113276) (lf 990869989521604622) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87650737709102135901454371) (lf 1135019265344110668) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 1035926877187637300) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 124809066528794) (lf 65427989127207) (lf 65427989127207)) (node (lf 3293463) (lf 118757322637334) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3260753) (lf 8560172045895129923620) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1144046255673950320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 1035940071327170636) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 936852083230507068) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171595) (lf 3473789) (lf 972886383780216892) (lf 1171595)) (node (lf 3959857203) (lf 1080958476085919788) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 1035947767908565082) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 972859992279531532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 98964972961844) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1135002771931299886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 1022424877082640398) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457101795695841518534718) (lf 1153043559927758862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499043) (lf 138547525812308) (lf 99517413499043) (lf 99517413499043)) (node (lf 109964384813188) (lf 8043699252721969889338) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500755017) (lf 124807723647008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 972880883940294682) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3539291) (lf 1153029267886997542) (lf 1253511)) (node (lf 8707709974640019669132) (lf 783720899873718316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415695) (lf 117654455763028) (lf 14027415695) (lf 14027415695)) (node (lf 13577312605488510992464) (lf 16846094398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 94566926155820) (lf 1044949469739221054) (lf 11879456909)) (node (lf 33538930286629) (lf 810743596075876398) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 1135033558256894052) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 8191291194421656813580) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 981886982408585274) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064114732) (lf 8486340042399976734772) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140202699612375) (lf 1022425976996937748) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 972874286467776532) (lf 3293443) (lf 3293443))) (node (node (lf 15503515811) (lf 1144031961552699399) (lf 15503515811) (lf 15503515811)) (node (lf 15503909063) (lf 963872581550260282) (lf 15503909063) (lf 15503909063)) (node (lf 131957033337000) (lf 1022413883442593828) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211569) (lf 118758261948448) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 140750642249760) (lf 1204357)) (node (lf 15637749925) (lf 131948912345095) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1044959919260631078) (lf 1958091) (lf 1958091))) (node (node (lf 5033385995) (lf 3391851) (lf 1153030368069730352) (lf 5033385995)) (node (lf 792729753094504590) (lf 9371783753541599313964) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5436448841) (lf 1144040757645852756) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107209818288) (lf 140752723771472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182836929063844724740) (lf 918829990421299246) (lf 999917877820375110) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 918829988206706734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564262040) (lf 1022398488668962828) (lf 14564262040) (lf 14564262040)) (node (lf 1007707) (lf 8117315068041846112270) (lf 1007707) (lf 1007707))) (node (node (lf 10403111055) (lf 963882479503720524) (lf 10403111055) (lf 10403111055)) (node (lf 174830805049390) (lf 8043744285419708792884) (lf 174830805049390) (lf 174830805049390)) (node (lf 1892579) (lf 124809066496022) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 990874387567869974) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3227975) (lf 8560081973902582349860) (lf 172037)) (node (lf 11745452171) (lf 1135033558995271782) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 963882477154910284) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1022424879901212728) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 3375481) (lf 972891881070002232) (lf 112711552835723)) (node (lf 11879702697) (lf 963864884968865836) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 1135024762163855446) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 140752723869788) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1144009971924451374) (lf 140753059381352) (lf 1253401)) (node (lf 1405189058262794264) (lf 963865985822670894) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610245066907) (lf 118756651851788) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224522429) (lf 1153029266276384782) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476983971) (lf 1144026464598868044) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 8855473082258443518004) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563297027211302) (lf 1044959918455324698) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 972891878788300822) (lf 3244315) (lf 3244315)))) (node (node (node (lf 57349) (lf 3424597) (lf 999917875538673700) (lf 57349)) (node (lf 95119232770189) (lf 138547525812344) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1144026463994675276) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114734831) (lf 124809066807356) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 3383707) (lf 1153035866433257532) (lf 2214731791)) (node (lf 12550840499) (lf 8855473077860397006892) (lf 12550840499) (lf 12550840499)) (node (lf 12544200348022960848916) (lf 1144034160576069722) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131093) (lf 936825693675978764) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738707979) (lf 1135006071070359604) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 9298194936729743179822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556749) (lf 138003205963790) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153061709118619870) (lf 972859992816402452) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 810740302977712260) (lf 139647037456468) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027664485213765386246) (lf 918836586618650682) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 14496325664) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227943) (lf 972886381498515482) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3440993) (lf 990910676418134054) (lf 1253509)) (node (lf 34637904994343) (lf 810742496564248620) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988943) (lf 1135024762163740756) (lf 14966988943) (lf 14966988943)) (node (lf 13577312604388730732592) (lf 1022431477776384068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 94567060504620) (lf 127557845188670) (lf 1204243)) (node (lf 33538661720085) (lf 810743598491795502) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 1144046255204073572) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 1153042460281896972) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094669) (lf 1035930175722176519) (lf 10403094669) (lf 10403094669)) (node (lf 1548475) (lf 9371783757939645825076) (lf 1548475) (lf 1548475)) (node (lf 17114587355) (lf 1022438071625023508) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 8560117993903508357140) (lf 3383707) (lf 3383707))) (node (node (lf 2751782949) (lf 1035947769988956250) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9298122885732774887482) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971)) (node (lf 3375413) (lf 118758396182560) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 140749299908640) (lf 90119)) (node (lf 3825541157) (lf 119855693889626) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 981886981401952314) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1044959919126413348) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 3424613) (lf 1153049059096592422) (lf 1646737)) (node (lf 34637770711055) (lf 810742498980167724) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845511) (lf 119854821228628) (lf 16040845511) (lf 16040845511)) (node (lf 132507057856689) (lf 140752723673156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 1135001673158066220) (lf 1153030369411907652) (lf 1812127763)) (node (lf 103916265447589) (lf 7896044228741662457902) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 9298240003512342544486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023655) (lf 7305586271203111387150) (lf 2023655) (lf 2023655))) (node (node (lf 14832607387) (lf 1080966174210916410) (lf 14832607387) (lf 14832607387)) (node (lf 12685058221) (lf 8855355988668131672116) (lf 12685058221) (lf 12685058221)) (node (lf 6376103969) (lf 1022401787874983958) (lf 6376103969) (lf 6376103969)) (node (lf 3293449) (lf 140747420975124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3309887) (lf 120960775323680) (lf 1335431)) (node (lf 3154485291) (lf 138547391594596) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1144016568390189114) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 96763667529776) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 3408241) (lf 999917876343980080) (lf 10403045515)) (node (lf 1450033) (lf 918828890037256236) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 139646433427540) (lf 7583965201) (lf 7583965201)) (node (lf 958547) (lf 122060287008862) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 981880385204600878) (lf 990910679236706384) (lf 810731505810817156)) (node (lf 16577257623) (lf 9371864819434403758126) (lf 16577257623) (lf 16577257623)) (node (lf 52232909905947) (lf 1022407284762116108) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 8191147080333092323342) (lf 2056379) (lf 2056379))) (node (node (lf 122056126677134) (lf 1080976068271767557) (lf 122056126677134) (lf 122056126677134)) (node (lf 12617973936) (lf 9371909858729212428340) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280644) (lf 137999044313114) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 972874286601994262) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3391821) (lf 7231970443788607258660) (lf 1351813)) (node (lf 26941055131661) (lf 131949449314311) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 9371909871923351961676) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1022438074040942648) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 3506553) (lf 8560280143281303289912) (lf 1171471)) (node (lf 11879686289) (lf 981879283478380588) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 9371981935014948159574) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 639588115048153100) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 98964972666932) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 8855419035764380090414) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 1044959917515800588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 8560226076996030562318) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894275619) (lf 126452763508820) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 9298239976024551850036) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 138000520839200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293473) (lf 8191345243114743496726) (lf 3293473) (lf 3293473)))) (node (node (node (lf 335889) (lf 3424599) (lf 8117360117232259432486) (lf 335889)) (node (lf 130304007577741) (lf 1144052852743716988) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1080976068808933452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1044938474623098940) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 3539327) (lf 8191345264005464424508) (lf 5435957261)) (node (lf 1466515) (lf 9298239971626505338924) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 1080983765390327898) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 1153012773467504652) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269907) (lf 1144013270459334708) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 1135002771931463726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553297944780) (lf 1022407285298987028) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067249) (lf 118757188173844) (lf 17249067249) (lf 17249067249))) (node (node (lf 88859811084653856798556166) (lf 1035945570965700694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512067) (lf 102261292957754) (lf 13490512067) (lf 13490512067)) (node (lf 132506789404873) (lf 124809468690464) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440941) (lf 140751985131546) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 140750105313312) (lf 155659)) (node (lf 7046897705) (lf 1135026961925505114) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1080966172667314234) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 846767996055027750) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3359079) (lf 1153024870511509552) (lf 7379454317793767374980)) (node (lf 91277957880799342247591950) (lf 837764094328520748) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978771065159878) (lf 131948912345172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419314385) (lf 140752723689542) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403111059) (lf 1144008872412823596) (lf 1044953873959944260) (lf 10403111059)) (node (lf 134702591025301) (lf 8855274920576303972398) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 9372081023002843512934) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 792711602964267022) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832607373) (lf 1135009369000722439) (lf 14832607373) (lf 14832607373)) (node (lf 16980091053) (lf 963869282075836468) (lf 16980091053) (lf 16980091053)) (node (lf 193520355475488) (lf 1022418280549646358) (lf 193520355475488) (lf 193520355475488)) (node (lf 3244301) (lf 140751985082388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3178821) (lf 999920069864292384) (lf 1597579)) (node (lf 3959775243) (lf 139646433263623) (lf 3959775243) (lf 3959775243)) (node (lf 1794251) (lf 112156897607756) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 138003206242352) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217674763) (lf 3359091) (lf 1153043562209460272) (lf 42334217674763)) (node (lf 11215841098488869093392) (lf 981879282807242796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 8855419057754612645974) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 17181638755) (lf 974899) (lf 974899))) (node (node (lf 1252047977019793414) (lf 1080959577006932014) (lf 1153042464845299792) (lf 1252047977019793414)) (node (lf 1107986675349635222) (lf 1080959575597416494) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608357357961242) (lf 846753702403866636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347516) (lf 972880883134988302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122056126677134) (lf 112159112495180) (lf 122056126677134) (lf 122056126677134)) (node (lf 140750106329264) (lf 981883682867068980) (lf 140750106329264) (lf 140750106329264)) (node (lf 65428391796839) (lf 1022431474957811738) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211543) (lf 8117396137233185439766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3178833) (lf 1153024869706203172) (lf 188423)) (node (lf 33538124849165) (lf 1135039055815114759) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 981896877006602316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 882808887701962812) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187983) (lf 3391869) (lf 8117450201319434911804) (lf 1187983)) (node (lf 16174686353) (lf 9298140892434703007788) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1135024762164019286) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 34638576115739) (lf 1035923578652753966) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369947) (lf 1022408384407977998) (lf 8389369947) (lf 8389369947)) (node (lf 14093884496544902529086) (lf 1044953870336065550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 8926462036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 9372080995515052818484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 124807186710560) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178789) (lf 140747823382554) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3440987) (lf 990883183661137958) (lf 598057)) (node (lf 8707709976289488486564) (lf 783720898799976492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1144026463994839116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 140754334220348) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 810742499986800684) (lf 118760543928382) (lf 9731956877)) (node (lf 31339638579221) (lf 9372080991117006307372) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 1144034160576233562) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16913440948) (lf 1153024868095590412) (lf 16913440948) (lf 16913440948))) (node (node (lf 12550627475) (lf 963872583764852794) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 7896044232040197341236) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 846758100450377748) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 972867689397911572) (lf 3195139) (lf 3195139))) (node (node (lf 11745435815) (lf 117656804851798) (lf 11745435815) (lf 11745435815)) (node (lf 14430036163) (lf 1135009369000935482) (lf 14430036163) (lf 14430036163)) (node (lf 1080992019110232232) (lf 17181728800) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408175) (lf 846766893925957664) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 118760409694240) (lf 548883)) (node (lf 15637749927) (lf 126452897726564) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 8855473085556978401338) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1022431475763118118) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 3309929) (lf 8560172052492199690288) (lf 2885787659)) (node (lf 97318524477583) (lf 8855274919476792344620) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 1080990361923141716) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9445818464107210014928) (lf 1130524466708447312) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 837765197128482862) (lf 1153049061109858372) (lf 1220629)) (node (lf 9002857885867424759956) (lf 918829987132964910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564376728) (lf 1144052852273938552) (lf 14564376728) (lf 14564376728)) (node (lf 1693419988130267192) (lf 972867688995258382) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 120958896783500) (lf 112155823800325) (lf 120958896783500) (lf 120958896783500)) (node (lf 16980091061) (lf 98964100251700) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 738672804677025814) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 126452763656294) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1135019264605585484) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270329483268) (lf 3506547) (lf 118759604338744) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 1135001672419541036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 1035945568885309526) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 1022439175968505948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 1135002772535476270) (lf 1044956074325377116) (lf 1237139)) (node (lf 66524279119913) (lf 8043744282121173909550) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350219) (lf 1022425976460066828) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304224719069) (lf 140747018321934) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11208532131) (lf 1144026463994478597) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1080962874132430900) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 118757591572506) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326231) (lf 140747555192854) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1153029267752779812) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1144046255204073479) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1080976068271964236) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1022431477239513148) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433743) (lf 3506557) (lf 1153030368875036732) (lf 1433743)) (node (lf 3557187619) (lf 94566053871660) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 1080983764853358682) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 1153003977374351372) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 98964099989511) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558541550665754) (lf 1144009971320258606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 1022425976594284558) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887647) (lf 1153049057485979662) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 139646433132549) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163408068740) (lf 918836585276473402) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500754985) (lf 124807857881120) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 1153024869035114522) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3318163) (lf 1153030367398641702) (lf 1384583)) (node (lf 8707709976289488437388) (lf 783720901215895596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966988999) (lf 1035945568885194836) (lf 14966988999) (lf 14966988999)) (node (lf 13577312605488510992432) (lf 127558583386174) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 963864887183458348) (lf 140751447654462) (lf 14026940557)) (node (lf 33538930286613) (lf 7896017207143898185774) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 1144040757645852772) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 990910674673303564) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 102263507681338) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064065580) (lf 8855274923874838855732) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 14967070935) (lf 1022431474555158548) (lf 14967070935) (lf 14967070935)) (node (lf 3326211) (lf 1153018271562596372) (lf 3326211) (lf 3326211))) (node (node (lf 15503581351) (lf 1144031962157006934) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 8486466146488078221370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 1022418281489170468) (lf 909421) (lf 909421)) (node (lf 3244337) (lf 990882084149297184) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 118760543928352) (lf 1335429)) (node (lf 12416589993) (lf 131950455947364) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 1080966173204283450) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 140752723427366) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3457387) (lf 972891880533131312) (lf 9597722763)) (node (lf 1071953480082866342) (lf 918828887621337132) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 7583965261) (lf 131949449314388) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 140754334384208) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182981044251920580612) (lf 918829990555516974) (lf 1044953874094161990) (lf 10182981044251920580612)) (node (lf 12416606375) (lf 8486421103894734667822) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 1022399588180606988) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 1153012773601722382) (lf 1007675) (lf 1007675))) (node (node (lf 14966546583) (lf 981896878013235276) (lf 14966546583) (lf 14966546583)) (node (lf 12685090993) (lf 963869283015376948) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 1022438071759241238) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 140747554947094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 303109) (lf 3260743) (lf 1153018272636338212) (lf 303109)) (node (lf 12550758563) (lf 1144040758115811430) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 8486466156383682871372) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005))) (node (node (lf 11611021453) (lf 3408249) (lf 990910677626093624) (lf 11611021453)) (node (lf 11879702673) (lf 8855401020266358947884) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 1144031961552814166) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1044959923018727518) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 837768495663366196) (lf 8560289170271767347292) (lf 1677910037)) (node (lf 1515701) (lf 9298122879135705120814) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675210) (lf 124809066414092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 972886380693209102) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013887651) (lf 117656804573268) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1035926878395613236) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 124805575901216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 1153035863883120662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139271) (lf 3473749) (lf 140751985213476) (lf 139271)) (node (lf 103915728511141) (lf 139646903238776) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 8855473095452583051340) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974511) (lf 138003206340668) (lf 1974511) (lf 1974511))) (node (node (lf 3288473615) (lf 3408255) (lf 990910677894529084) (lf 3288473615)) (node (lf 12148170915) (lf 1035922480349102124) (lf 12148170915) (lf 12148170915)) (node (lf 12544308438262509879316) (lf 8855473103149164445786) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 118756651302924) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270046982567772170) (lf 1135006070465789959) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126003273486450858) (lf 9371981913024715604014) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766861) (lf 1044959917650018318) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153061709118554334) (lf 1153003977911222292) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 810742502000967812) (lf 981902375437156438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736542807803314182) (lf 9298077849736501100602) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 15235481632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260711) (lf 972891879056736282) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3490145) (lf 999917875672891430) (lf 1384581)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730767) (lf 1144031961552699476) (lf 16040730767) (lf 16040730767)) (node (lf 132507192074417) (lf 124809066872900) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 17181638718) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9297969756748374245422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 138546787582052) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 1153043559793541132) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 1035930177937129530) (lf 12684845205) (lf 12684845205)) (node (lf 16980091067) (lf 918833285667848244) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 1022439171136667668) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 1153022669609173012) (lf 3178761) (lf 3178761))) (node (node (lf 3288670247) (lf 1035947767908483079) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 9371909862027747311674) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 1022425978070679588) (lf 909411) (lf 909411)) (node (lf 3391797) (lf 990883183660941344) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 846777889042399264) (lf 155655)) (node (lf 7046766629) (lf 119854821228551) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 9298140900131284402234) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 140752723410980) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 3457381) (lf 8560118009296671146032) (lf 1384601)) (node (lf 61027123585063) (lf 9297969755648862617644) (lf 61027123585063) (lf 61027123585063)) (node (lf 14966907023) (lf 1135026961187029076) (lf 14966907023) (lf 14966907023)) (node (lf 141303419347153) (lf 124809066889286) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422740499) (lf 1144008871808172037) (lf 972891881875308612) (lf 3422740499)) (node (lf 103916265447573) (lf 8043618181331607306286) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 9372026979807314968678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023639) (lf 972859992413749262) (lf 2023639) (lf 2023639))) (node (node (lf 12684796045) (lf 102263507845178) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 918833288083767348) (lf 1548469) (lf 1548469)) (node (lf 6376005665) (lf 124804636344342) (lf 6376005665) (lf 6376005665)) (node (lf 3326217) (lf 1153035863748902932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3350935) (lf 122060286967840) (lf 1597575)) (node (lf 3959791659) (lf 138546787418119) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 9372080998813587701818) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 1022424879364341808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 3441009) (lf 140751985311792) (lf 11476787339)) (node (lf 62125695688749) (lf 9298077842039919706156) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226405969936) (lf 1144052852273938516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 124809469689950) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 981880385338818606) (lf 999917878491463760) (lf 1237015)) (node (lf 101167016493206) (lf 963865983540953134) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232909840411) (lf 1022408384273760268) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 1153018271159943182) (lf 2072701) (lf 2072701))) (node (node (lf 14899429526) (lf 1080976069681348684) (lf 14899429526) (lf 14899429526)) (node (lf 17181409464) (lf 981883681524891700) (lf 17181409464) (lf 17181409464)) (node (lf 107598678076773038304280612) (lf 846761398985261082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 1153018271696814102) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3440973) (lf 972880884611383332) (lf 1613957)) (node (lf 33538393350181) (lf 131950456012912) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 981896875664425036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 1130525564609478712) (lf 16980484269) (lf 16980484269))) (node (node (lf 1215980696489771014) (lf 3187075) (lf 1153042463234687032) (lf 1215980696489771014)) (node (lf 16174686381) (lf 8486484153190006341676) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 1080981566367072342) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 963869285229969460) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 981880384332185646) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 140752723214348) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1153035863346249742) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 126452897726548) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 9372026952319524274228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 124806918242336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326241) (lf 8560280124589605617686) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598033) (lf 3490135) (lf 8560081975002093977638) (lf 598033)) (node (lf 103915460010125) (lf 1144052852273938439) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9298239989218691383372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 1044959920737026108) (lf 2089199) (lf 2089199))) (node (node (lf 3288604689) (lf 95666437472263) (lf 1153042463503122492) (lf 3288604689)) (node (lf 12550824099) (lf 9372026947921477763116) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 9298239996915272777818) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852564533) (lf 7674638245168773726220) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269899) (lf 918836587491065914) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1144009971320422446) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1022408384810631188) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 140747420729364) (lf 17249050865) (lf 17249050865))) (node (node (lf 10847144904496058220550) (lf 1035945571099918422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430052551) (lf 1035930175722389562) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404841) (lf 138003608223776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 1153042461221421082) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 14496022560) (lf 286731)) (node (lf 11342766245) (lf 1144034161046044762) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 102262635266106) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1022420480646676518) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3408231) (lf 990888681219276848) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 7896044227642150830124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999913480043151502) (lf 8053882964) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419314353) (lf 124809066971216) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013756563) (lf 810743599364210734) (lf 140751985475652) (lf 12013756563)) (node (lf 134702322458773) (lf 837765196256067630) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1135039055815180400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583224) (lf 936826793187606542) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 103364428988556) (lf 1135009369739460666) (lf 103364428988556) (lf 103364428988556)) (node (lf 2072765) (lf 981883680853753908) (lf 2072765) (lf 2072765)) (node (lf 1585318752055590944) (lf 846759199962005526) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3260685) (lf 1153042460818767892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3195205) (lf 140752253059104) (lf 1335443)) (node (lf 11745468587) (lf 139647037456484) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 1035940071327039564) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 1022438073504071728) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 3391859) (lf 1153049059767681072) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 94564711563308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948553) (lf 981902374564741206) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 17181728984) (lf 811091) (lf 811091))) (node (node (lf 1253527) (lf 1080959577141149742) (lf 1153043564356943952) (lf 1253527)) (node (lf 135252279607446) (lf 95665565368366) (lf 135252279607446) (lf 135252279607446)) (node (lf 104576584825608357357895706) (lf 1022420478901846028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675216444) (lf 1153024868229808142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 158331889188880) (lf 112159246712908) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 9298140896832749518900) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130517866014703642) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227927) (lf 1153022669743390742) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3211601) (lf 140748494716964) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1135039056553410672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9298140910026889052236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 1022424880169648188) (lf 8523751535) (lf 8523751535))) (node (node (lf 11745239183) (lf 3416479) (lf 8560172059089269456956) (lf 11745239183)) (node (lf 8855234388183685070992) (lf 9371927868729675431980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 1144031961552978006) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 972858892767887372) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 1080959575597547566) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398294605) (lf 1022413881966198798) (lf 51133398294605) (lf 51133398294605)) (node (lf 14093884496544902398014) (lf 140751985033230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 9060679764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 918836584202731578) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 138001326243872) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195173) (lf 972874286870429722) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 140748628934694) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 7895990184446622285868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 9372081008709192351820) (lf 14027415751) (lf 14027415751)) (node (lf 62129722499121) (lf 124807723647038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456911) (lf 837764097616855084) (lf 140750776483902) (lf 11879456911)) (node (lf 33538661834789) (lf 6862999539014284247086) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419007622332438) (lf 9372081016405773746266) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 140746884104204) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 8043618184630142189620) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 1022420479438716948) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 8560027921910960783380) (lf 3227907) (lf 3227907))) (node (node (lf 15503532199) (lf 1144031961552699397) (lf 15503532199) (lf 15503532199)) (node (lf 15503777987) (lf 1144016568389894202) (lf 15503777987) (lf 15503777987)) (node (lf 128108541313192) (lf 17181925408) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457327) (lf 882795691481792544) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 990899676335603744) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 131948912345093) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1035930176930496570) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 124809066627110) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 3342697) (lf 1153029268558086192) (lf 1812062219)) (node (lf 131403519221903) (lf 837764096744439852) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 126451891093588) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9445818464107210014896) (lf 1130525566220091472) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46732801122323) (lf 837765192095219719) (lf 1153035867104346182) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 7896125293534955274286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 138001326563388) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 1153011674090078222) (lf 1024123) (lf 1024123))) (node (node (lf 990895282450497676) (lf 112159112200268) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16980091053) (lf 1135006070466052148) (lf 16980091053) (lf 16980091053)) (node (lf 811075) (lf 1022431474689376278) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 828744798566613014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3162439) (lf 6789194542823244169252) (lf 1089541)) (node (lf 11745452195) (lf 126452897874022) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1144026463994544204) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 846777891659677752) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988683) (lf 3539315) (lf 972885284000137272) (lf 11610988683)) (node (lf 11879702701) (lf 1144008871808499756) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823225868432) (lf 1080981565830103126) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023669) (lf 1130525567025397852) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 1135002772669693998) (lf 140752254074972) (lf 14429642899)) (node (lf 66524279119897) (lf 963865984480493614) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610379350171) (lf 1022431474018287628) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304224653533) (lf 7305793436785970806798) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476967587) (lf 1144026464464650316) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 98964100382772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 138003206062106) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 8117450180428713984022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3375445) (lf 972891879727824932) (lf 1368199)) (node (lf 97318390292645) (lf 1144046255808168048) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 112158239916108) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1130517868296405052) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 3539325) (lf 972891881338437692) (lf 1187857)) (node (lf 3959840787) (lf 1135001672419672108) (lf 3959840787) (lf 3959840787)) (node (lf 51132995510293) (lf 119854821310554) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 792710503452639244) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 98965107179572) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 8855473078959908634670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 1022431474152505358) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 675621310113693716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641602578041397330052) (lf 139646903238740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112163609419908) (lf 8486421110491804434490) (lf 112163609419908) (lf 112163609419908)) (node (lf 66528037642341) (lf 124808529051680) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 140747823628314) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3375457) (lf 972891879862042662) (lf 1646727)) (node (lf 1433647) (lf 9297942734051098345516) (lf 1433647) (lf 1433647)) (node (lf 14027382927) (lf 1080981565829988436) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510795824) (lf 17180680254) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 981879285692973100) (lf 120960775323710) (lf 14027202705)) (node (lf 31339638464533) (lf 8043591159733843034158) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 131949449314404) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 999917873928060940) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 1035930175722176517) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 837768494790950964) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 1130517865612050452) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 972878684514353172) (lf 3416479) (lf 3416479))) (node (node (lf 8486285992611741450374) (lf 119855693725786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8855401027962940342330) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 846766896543399972) (lf 893027) (lf 893027)) (node (lf 3260721) (lf 140748494503968) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1044943972181000224) (lf 1597573)) (node (lf 15637815465) (lf 8926462052) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 9298239979323086733370) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3506539) (lf 8117504237917893689392) (lf 10403029131)) (node (lf 1071953480082866318) (lf 7896125292435443646508) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5436448785) (lf 1135039055815114836) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 120960775381084) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876947) (lf 95666437783598) (lf 140751985492038) (lf 10268876947)) (node (lf 12416508055) (lf 8855355985369596788782) (lf 12416508055) (lf 12416508055)) (node (lf 52233044189267) (lf 1022401787203895308) (lf 52233044189267) (lf 52233044189267)) (node (lf 2072827) (lf 7674638246268285353998) (lf 2072827) (lf 2072827))) (node (node (lf 14966546575) (lf 112159246549068) (lf 14966546575) (lf 14966546575)) (node (lf 17248526521) (lf 8855401024664405458996) (lf 17248526521) (lf 17248526521)) (node (lf 1859747) (lf 1130525562327777302) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 6936714444521079078934) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3293511) (lf 8117396144929766834212) (lf 565253)) (node (lf 12550758539) (lf 1144040758250029158) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 8855401037858544992332) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980517101) (lf 1130517868027969592) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 3424633) (lf 999917876880851000) (lf 13758505101)) (node (lf 16174686383) (lf 963864886311043116) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 8855473100950141190230) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 140752723886174) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 918833285130780677) (lf 1153043565162250332) (lf 2214797335)) (node (lf 1515689) (lf 9371909855430677545006) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029675162) (lf 1022438071088152588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 8560181040999756775438) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8338730055520019054755) (lf 119855827861588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 9298194940028278063156) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394310) (lf 137999715434528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 990910675344392214) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204807) (lf 3490133) (lf 8191345250811324891172) (lf 204807)) (node (lf 97318390243469) (lf 139646433427463) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1035940072535146572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 990895278759051324) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 3441023) (lf 999917877149286460) (lf 5435957263)) (node (lf 12148170899) (lf 9298194935630231552044) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 1035947769116541018) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 140746883858444) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270064574753816586) (lf 1144013269854748677) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1126003273486450842) (lf 1080959576134516782) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832853197) (lf 1022399588717477908) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678942) (lf 738671705165398036) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 810742502202318980) (lf 981902375571374166) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 9371864826031473524794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 16846094368) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 1153035864151556122) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3514795) (lf 1044953871946678310) (lf 1646725)) (node (lf 34637904994319) (lf 8043591158634331406380) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966939847) (lf 119853479051348) (lf 14966939847) (lf 14966939847)) (node (lf 141303419363537) (lf 1022438074846249028) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812111379) (lf 1080958477495304236) (lf 140752253059134) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 9371756733043346669614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 139646433427556) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 1153049057351761932) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328853) (lf 1080966172666970117) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 7896125296833490157620) (lf 12685107381) (lf 12685107381)) (node (lf 1827031) (lf 1130525562193559572) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 972880883537641492) (lf 3211529) (lf 3211529))) (node (node (lf 3825541159) (lf 1080983766262743130) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 981886980059775034) (lf 5436416069) (lf 5436416069)) (node (lf 1007727) (lf 1022431475628900388) (lf 1007727) (lf 1007727)) (node (lf 3424565) (lf 936845484885409824) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p37004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c63bc8870a433233c4355217886648562188034885310a42128034a4271d2c908d18710d5483e2e585b8a41b224446f520b8d561d2a904c59d0b3e00d2903c645179247f68fe8bb6a40b0dec1b05203899215d42a25201915621228ffc8e10e9547f636f872ca3f719d48fcc8cd119e22928f0d15711451fae31891e10cea1fac8fbc8db114547d620e871923e147ce25e854f0a5547c646e877710d623643bd88cb0aa61cac352852aa3df193c8f6c7190e9947ae3838139065547a68e588d8a3cf1b4428751e58dee07bc5de4891918222428f1c2290515478611282a70515456e8ad860aa3bf126433b51dd86f62dda8e4c75323920a2a8edc60b10de22ac44e51d98c3a18641ae51d7858e09b28eac0c104e5474e26487070aea04e4287474b8e321d2a8e8c4990ce5473e43488db1085473643491cb91b6232a3f7c8ab0fdd0a4638c822907320a443a991c98fde22ac47051c7821204928e2c33b00de201c8e1c8a10f050c6e022820f036a076a188c3110d7e0c6a8e0c7a10a7f23243df4163899214fa0b0c163001a05828dfc0e1035d46f616d835ca3770b6419551458e0a45128dcd01d07f640828dbc043029e023280fc1b503b1406602b822f046207da808d011203e0fe480c501187fa100480851b5837609028d9c405080e118a8d8c6630846189a8d7c00f0002091c0e651ad80ae084c04651ab84120ce27b1c17b03023d8a8d4c22f0c92469e2138626a343080c0078001048e07348d082aca34b0164205808ca06740cc3389022a347105434685f0a3431fcc3e7c8c90f9d20de4638836a33f1054046519d897613aa0bbc66b092d05d60ba81770069466e46d880ca3330d0428d519785c60cfc0f58328a32b04bc0d55191a2ee162a8c5c8db10ed461e3bb88dca28f451c2a2518187da00d28bfc72522f308cc1bc8360a2eb035414f5167870a0e928a9c647071a09c28a7c7190732195c114875122da0d5a65fc5930dce18dc8b34b579a0e2d5c682914f11961dec43488d9192a45fc38c915318ba459466e84bd230e32fa8b2c7230abe45e28a9d17f22ca45648a95165883a454e66e816b197d453e5ab8d051a0e1c6464a86e10aae1cac3198cf096af341c5ab8a31072e453c35b86bf0daa1bac6818bbb19e23254378915322ca1dec42b888111761c3c8ba833318ba03041958199026a04bc09251758b26155431a83c509c20bdc2d451538a8e15842b1917519ba317443484bd078a1dec42b84d8a29f2d5c1cb86470e3e341c3a285470ac2158c8ba8c9519ba317443484bd0ef6215c8a74b5795b6454c6828b5722aa33728bfc567231545562b0816b0e3e45528bcc16b22ab15e4216854096af2b6c8aa91531a0a45fc3bd885716ae325425e856318ba32548a7cd030db613641e28cf096af2b6c5ab914f182945461af83610d7e18543a2514f82d2454c682838f0e3e4326170835e96af341c56d917f0ef61f843fd91531a0a45545ab88dd0eee22bc435856b071e1c6451890c922f2453c17182d9177633c40ee81cb2091432668391531a0a45542b5838f0e3e1c64864836917761bac3a2864518ba10748a8514f844e0e3c38c91791cbe340c378918117760b4c36e914f0d69460638f86eb067a46543a251798e3e0da41a48bbb0a5e1bac20e87450c8a31725abcadb0ad60e3c38f8719146245e468186f10e96192c32b8b5701aa460460a836917761bac16c833d0e8a0c4c1d28615042e0a8c0f881d8a2f315ac1c7871f21ca45e44388779102a46448c08c14a3231c7c113919117761bac3a282d9067a4656314831323270e940e082a5049d4646113871905a60d640ab81950326340c05581150de21b7417f874b066617d41d2918f854a094a8bcc71922f145568a98d05231e455466e518f8a8e05ac64a855518ba0e3c8be5153a2fe1dec4658d070e32454a8c2c723084e150a8bfcd0710d223648b28d0522fe462c8c2518d8e4a4606170816906bd32fe8bf918b0e3228cc8c68cbf0df21d2c8c0864b0cae33745ab8723085a03542a28493092e133c20383f4a31b45fc8c4518b8ad615b466e8cbf22bf1c8c0b5915ea30b341c8c28d04a31304e40d35185a2fe1c648c286ab0df232fc09c81a7230f055c0b58cdd0a9a14b28c2d17f0e321d2c32b8b5701aa460466e918382d606a28c0c7190e9618042a69150a2ff1c642b3857919ba15348bcc57f197e1be42619178a2f703540d45165871e341c43491750e3e45ec66e816b22fe45943a2517f8e3e184c2bc8540a2fb1c7c32284270e8a1af42a1517b91b221a468387190ad6340c8aa8c950de212f48bcc74b0c0214aa8bac7190ac233742b5914f22e945de8ab8876a2eb151c2b0856319ba317420e852aa2e71c8c2648571085a14f28b1c723099215c42168544a2a7458c8a951718dc618ec1b7872ca2df1c643a787510d4217d4396516d91ba203e467880ea2d715c42b0853ca2d30b4c1a95167839616a28b2c71f0d7a10b42a151638aae32528b0c71910d221ac3bd87771196237439585f50e95457e21684c90a89457630588dd22b7233c44d51598e3612f42a8852aa2af236c46c51558a9232528a9c63b0e561b8464a51518a56453e25e8c94a29b150c3688362a297155426c51498a86451e26784d1006945162cd866503ea171a2f5c7010ebd17a62f4808b0bd5) (ReplayFast.packedGroup 6 0x3dc04643519052205a1a7c34f06a20d562c08bca86a30d3c2b38737150a19245c386431786193c1a883550e950d4639b8a850c862f0c327834f0ace19245c3871d06a21d441aac8d911b6232c2ac927686a31bdc5de86150c1a210a1a7c737150a19245c3871d0c2a18348668bcb23fa49dc46988cb1156236c44988d9069e0d445d6874d0d5a1bdc8ba8bbd06aa210e1cc8afb03ea0adc14e474d8c862f0c3278bb70b261c7430a860d0e9a0e6457d82b712a20a721a8c6431786193c44a856f17424794421874c869f1cdc5428643178643345e58649170e47f493b88cb11b6236443488d1118222c446988ab113a193c5db86df0b261c74056862909723f645d6841d0c1614c42958351069e15bc4244fd989722edc2c98b870e3a254c26484cf17422e541ea86f9078a1d3435a9113069a14e47ec51fd8ab62e528bac0ad0e6e2a148668bcb06ce47f48ba8849974221248f2c6f7177a1bbc307860d07e6483c8f285c6a41f190c309860f0c1a0fcc24685bf240f10542f948498e6e2a143218bc3219a2f2c327871d10921d328fec39915f647d615b83a8a2eb1cdc5428643178643345e5864f0e3a185430686f910921d341cc8afb01aa0adc14f48498e6e2a145db86df0b2619245c3871d11b2237c46d88c1119622c493b86b509722122866c0ad0c2218343ae49559156224a424c6130c22151c2a9853d17591cde38e862906da1cdc46d88cb23f91cde39b8bad0af21cdc5d6927d179605ac05686130c22480c5d0856d0e93144489c47378e6e49e45e54737844e1c7430a873707322bec3a480d524cd1d2644c88d9111a18543068849170e19045db8bc30b26035444a82a30e9225460f081f5241e2ef2424c6290c2a183420e860b0b2a03549324737844e0db4406871d06a61ab446c922b09821d3c5de86570ade490457d40ad8c521854306927917961c6491b8b77015a2eb439b8bc30c821a24321863f170e2a145e48bb7083a089c2a9859324ee234c455889d0c16195c8ba8afa8e6f49e45e58737015a15ac5d64843a46e2ddc1cc8afb02721ce606a81aa8e6f49e45e5864f246e2ddc38c86150c1a1cdc3a5875124de1bbc37c8399177a2e8457d81f502720a741d1832e8e6f49e45e5923716ee1c6431488d911b6232c39b8b870c9219149038a8506da2f2239bc8e11156227493c8bcb0c9e02b45d6923716ee1c64314841d23ea2f243238bb7150a164c113860a815b49e45e580ad0c8e2a1431f8bc30c9e2edc3228b870e721cdc93d86290c2618445ca83c50dca212424e884311b6236444a85670ada14f42648ba0912b48dc5bb87190e961d449378399177a49c457d48438b26220442185a9049a113a424cbb7170e2e541e28953219a0f5c206849d21b102b693c8bc9015a2a1432187688bc70fcc2df44c191b2203425fc7190e9a1ab41a940ada4f22f2c91b8b77044e0db493d927711a2230442d88d311562124443862912aa25445ca86e1250a18042fe864f0ca62f0c3208b87176e0f1422385a50b5211342018207038602b42f1889510ea1dcc26c84bf0982005a942c8cb11b6203493c8bcb246e2ddc38c86130c224a145d092870d5a0d640ab9202a50f132446c880d24f22f2c91b8b770e32184c308874b0ace15140ab91d302721c1c1ac850905a210248cc91eaa50b232c46d88d924f22f2c941c6f90ada1d2a93dd279179648dc5bb87190c524a0c2648ba1172a1be49428bc90ab62e1c3248641150a2f0c1b6864f240e232c46d88d90e96159c93d52858c8a15545c352838c22151c309816b0a854a0643c858c86ab1c7430986110a7a15142a3815724ee0d5493fd19b119549f62bd86130c2218340b585450d8a1d7a93dc6130c22151c0b58540a4f31604308860d0bd549de38e862924721caa93ac4c30ad214aa939c8cf10f149c637c924086c30dec1b0526f8dee194c3a5526d8c3e1b342a1526b885a189a905c87d241549a631f87670e7d499e325865324cb0a8c0fa8bbca44312ac24852178846118a44dc411011921ae435889b244145362cd86590c4d4526392914906c6453417382e9242d1ede46387b6a4c71f0c8e1d1c300dd45263928625047a08fc8a452618f82201645c8804a4bf105c046480990ea202292ec4c309d9496e2de85eea4b3190434a52478c9e491a92bc6c706b94956327874aa4a7197c34d5251913a182a927c65b0ead493637f8756a42b1c9436882e705d248542a247778eee23328f8c71b083a18e48f8477b8ef6232c39643618e4a08e41b0524b81aa124a923c71b10fa491c9055231a4622192924c649018209c2923c8690e961dec35088cb0e55491646d8868a4171c6c297852d0c02482a921c7190ea149065d0923f87e6451291ec549172945463929150a477196c3ae52398dc22e5243ec71711b223743bd8777119621ac91c47798ef221f291cc52f0a5a17e4352872aa40b1c94902523782d248d61bd90c8a44f0ccc15283a4a1931c9486445158c76489c3a545118a22022428a450d8e0e04e419845078a1a1b1428352338cba189a918c8c111bd48be217842b006948b638c872b23d248ae38c86f70ca61d322ddc5950b7548a62cd866307e61c0c2e35227a3d21cc2912c59b0b3e07da911d15d0e95488629586af0c15487e3bd88990c15487630588cb11b6226290dc2bf0751)) (q (ReplayFast.packedGroup 6 0x216243fc8cf11051e1e46d87868763236c1d8478591b61e12430c8db1119214e46d88608ee322843b84831914220c23eec8a10fb91f4e45087d28f1f22843c747f791421fda3cdc8a10f3520f645088529077228441e476f91721dba3edc8b90fb51ebe45c87ae8f4722e43d14829917220ea401c82910051fa641487e890cf21fc433485f90fe217a425c87f1095225e4559250836722ac0d94885915622a243ac8c1117d1ffe46087fe90b7230442d483591822212413c8271069215641388969083209c42a482f904e2102412c8751049208643a88208ff321d43fc47df90ea1f7a3eac8750fa91db6464876c90572324417481b9192206a3dcc8c90f711dae463876a9047231c41147d7918e1f5a35ac8b70d691f2e45a86b48f9322cc35a4787915a1ad2305c89f0c150ec641583b083671f2c0d947858f9206ca037c78700dd1dfe3c2806e8efb1dfc03747758efa01ba00bc775002d1dc63b880168ee71dcc00b476f8ede005a3b6c76d002d4b461e286350dca11340558273038216a21a9c71d06a50d6e38e835a86b31c741ac472b8e2e1caa399c7170e651cc638b87308ea71c643a9452f8e3614ba295c71b0a5514b638d852c8a631c6c29845a78b26169a2d4c5930b514a36390928ca517166c94552bb89564aea95bc641256d21ae392886aa4771c8491d52698e3e49a2927c721249d471e02191c6a4071c8c90141638e46058a8dec7252379407e107901ea34708848d141f780ae07da1fac05907e91d6e390875a8eb31c843ac475d8e421d723abc7210ead1d7e390875e8bd71c842f541d9808a07622a0c7230a810d9639283648a8b1c8c2a2453d8e4614f22a1c7230a8545f62ae917c8e831c7c3a041bf8b3e06fa1dbc59d076d171e2cd85c6818701040614125808604922e2c59b0b89170e2cd85c28b83166c2e045bf8b3616fa0ebc04503ad077e02281de83b701140ed41dd808a07721e8c04707a10f5602383d487a7011c1e943d7808e0f5a1aec72506b90d7e392835e86c71c941b151718e2e45c23a2c71f0e891d0e38f87428e7f1c7c39f473d8e3e1cf2961c71725854afe38b92bea573011495c529b8c864a6a936c72324d9489602b9224a59f092c1238ee28ed71dac00b52cd8da6044c96452cb8c4208fc11e86d3099b132c2668034a593188430f80a924114b1e0cc8193013e030a962c6530b714b0e38d871d180d4b0631b81cb049d4afe38d871919dd44f602c850699871bdc37c8cc2a2233cd413e906ea0bf44f482f85a32221405e32b865316b53fd680b85a31fe94af621780d301514aee32e842309254ae603a802503b54ade32e84ab0d35444e32e91128ef71c5c3bd52b5a2ae2202959c6df255f08a4939c399255d233693988cca5630b1c13a52af8cae130638b84c0a55b05148e252ab8dbe18cc2c9871711021fec46585a90602135c39952a98dbe18cc396c7170e594a9e163823304dd4a9617e824f254720043f3c8ab0fcd1cbe38b872ea2d308a48b452a183c20a9414551cb898615bc29644c18e5a472c260480d8ade1d2a3bdc77b101913d627a86d2a53f010c02282db06fe0c6294ec2fd110f221c4558800a537010402282b9045e09ba94cc38706214a5e44288c10fc94a560e58df8a52707ec70d526580de499405a5291878a4152947c11923894a3632d8758a51719642e0486990d2236c43b858aa39f473c22352898cbe0afc34b52879156221a942c54d0ad6145293ec6530b6d49ee42988a10f851e0645c878100dd3f667ec806ea4f3221446088d0a4ef13dc27f81aa8f57231c3d548af919e22bc35a48ed86d60db447647838f0601ba8f2d1e50f5d1e8646487a0a4e32a24933c36b153549968c5877ea4af1fe443a879ca49b03f40955241a48215242a58c34a483313c2aa8c868feb20143fa478b835e14fe29f878aa41f015402b8330a3fb1b9c458c8c111621ad23fec2fd119e1ff28fbc7bd0f2b231c3ca51e591721f028c5c8c90f15461e0a6832aa2f30db41b588eaa2eb1e2c46487aca2d715ac654511389621a6a4fcc9f913ee0232866c85709b91e0e3c1811d11421e927ecc78111722142164c2c901191f4645c87d092a328ac517808c81e303c404648d982a6023244ec2cd0596023244cc65f053d22560a084ec9127456437085f90e5521ae0b49178902f205c414887290cb1c8437e86610eb11d368c58868815b02b491b8b768bc7495c3ac434f91822192056c0ad069e2f243228b870bc62eb43a68561172a212628888438aaa44da3a6c5e3175a0d3c5e486130c2213248b545e3869e2f243238a85044e19145c3863f17861c74314841d0bc6159c3a68ba10afa2f2c327854b112a461c43547518c1619cc8fb88988e9b18a438e834f179218fc5e18bb70b26191c54282270c8a2e1c20e874d179616042f1c34f179219145c3841d0c8e2a141138bb70b2618fc5e1871d015a18a4308860d0ea2172c5de85e317421d345e586fd0ead178e1a78bc90c7e2f0c5db87510b962ef42e4860f0c1a1c0c2f14751869e2f243228b87083a191c5428227176e164c31f8bc30e3a02b431486130c2218343a88ba1249a2f2c327860b1132236c45186730cea1264153924b15f51d461a78bc90c8a2e1c20e8647150a089c5db85930c7e2f0c38e86290e9a43345e5474d8c9e15bc37c92228e6f) (q (ReplayFast.packedGroup 6 0x455c8cd84bea88b1b3c361832ca8871c74a2088971026238425f54418d521ac4a1fd1ed287b45b41a95409885a15e42a25181899a50242828137230150ee10b81daa3f747ec3955439843207629ccc54d0ad64e62a1bc6e10aae1cba44dc047113550d604e80c2a867155c2a68c80a86321d4386542f8ade4d42a16c56b166950ae37286e70db22e52a14c4c30976321aa13c6f50ad213aaa12d0df21ae161c80554238bea47b2a10c71b0e3233b2a0fc787117550763568352a8370414094541981ba036c7ff5417812e031a786c0e901be3c32a0ac7af02513dae01d803f007a3daaa09c1fd03d1504632b82290981385e7438e170b6a3aaaa07c63b0dc21cb2a06d40b17961ba4652540b8db61b745cc5409899a1422a03c6d10a115016114828ea2d310148b4540390ea237aa00c1b103994ffe12f81d8a7fb360417d8e048e6b1cd41e98462a2d745ac65e522d8dbe48b29fdc63b0e614fe625d84dca7ef198c0f985c6a7eb046c9f9c7a10f594fc632b8752a7df1b5c39752ef8dc24bba9f6c63527354fae3c787a4a7d3107422653e78de21d3a9f2c6f90e9d4f8e0fa8330a7c31aac300852aa7bf238c46a92430e9e17d4350872aa7bb0d9c39753db8c8e1cfa9ecc2e10da54f5e37893aaa7ab191c1c6873e918f195c46353d385c20d729e8c6630e060fcc2df53cf882e17ca9e6c1cb0dce169a9e5c74f0c061ab41ad53c986d622da9e3c65724854766375873e8bc71d8c1be91d90bc61cfa9e2c6f311614f0e37583890e7d4f0617181f6a77f08bc13853bd845e0a7a9ddc22f0c4d4ee607080b4a76f1c049c14af986d62be29dac1cb05f94ece319863b15a54ec625e852ca7370f142d4437f86fe4e6a9d7d2110a5d1d76333875ca75b48bc31353ab8e5647a43a753a98c0a14aa9cec6e30c764e729d3c09d00694e96334875ea74718ec39553a18c724bc29cfd16124154e761b78732a7370b6c1af539990fa1d3a9cbc5c90b814e5611c9340a7270304324822f056e09c29c8c5f70e554e3e40e87a302354e3636b86e119394e2e3c388caa71303a4931d263035d4e1e1c383a6a70b022c043851aa707199c3ac5381897613b29bfc6d725bd4df63128270a6f7130c25e8c768bc7183430a85e2a3b31adc35f91d90eb14de62fe874aa6ef199c3af537586721fd415a537387de00d29b8c081096d4dbe216853ca60b0e04982536d8f421df29b5c0810a354da637092df239a22329b3c5f90e554d96213933ea6c705cc9ac5361844e0b4c1ac535f8c8e0e5c3a2535d897613629adc6f90e9e45dc2c65359884e157c2a153578dc21cbc466858ca6ab216c43a88b109ba0bb43875353880608347eccfd9094d4d4637886d726794d3e3bb872aa69b18cc36f872aa697158c3a2534984664d029a3c1d304d94cce25e9332a68b1b8437c9343a67216329a0c37723794cfe32480c108d14cf68b0852b0bf2180439591e90e95033e15e80cf053d4cee37488b0a6671b842a8889322c214ac46e9332a67321e443b877722ae4cde39585f50e954cd68ab852b266718043a55331878a18d4997c6e50976136442e8857250e214c2d284eb265b17241ec85bea65721c42965329871e1d0a993d1e90e594c9642f88d4a64718d437284bb0aaa4c861e284d9088e480442e531f8db2130c986531d8b8e16fc10a85f2907320e441583c8a63748642955319904e01ba98bc70b262b218445d53138b921c2a988c8af11b94c3e43887caa61b0f1493a530b8eee22f2984c2210bd94c1e36c85cd0e194c161198362a50315344499280a6071b5c2a68893117a1c3a980c7f90efd4bfe11c835ca5fb4bc429752fb9ff616d481452f98efe4bde3fc82b2a5eb17348f9c63523e549d62a7927511194bce90c888ca5e3473439952ef8c761cca449d2190eee224a8a5c3c509761b948a5476d8eda1e5a976c12b0f561dd215ec2bd05760232975c54b083a2282974c54b254d4b9e169835aa5cb1694971c4d925c3217c44452df8ab24b7631c872aa5b71b5c31c855325624b668e6872aa5af15242c552d58ac619143a152d389ee1462962c5570b154ac62618553254f107429552858dfe15f43ad527d842e077a162c2c50582023293ac4d910b621b2932c6db0e1549463bf87f90569493631c8559245947ce1e285a4a3ab18cc39951cb84520d6a8e4c21f0be146be2a88892891f186c247516987660fd28a3c8710a55236e1418896919f1734385488d883a2232464c03924c9231e38c91c88a2b1c5c28a48c18e2e4a12449c71711251fae15387ea917f1c8c8a345e38e42178a148c657052122e62ca92c4916f1c748b448b5809a4932459c59524f922b632192b09157190c95348a98e32472a450c71b24e9227e32491d4911b1c6c8f94883840646ba1abc71d06ad16962c985a4823700ec08d45b78b2a16da0e7c03d039d074601e81d0839b00f40e643c9807e0f221e3c03f078d0f2e01f83ca816700e405940af807202ba058c039016102d601c80b482570134095412d809a04b2094c04d0251032602580c8818f012c06340cb8096032a0f2c04f03c9079e02781e683c7013c0f143cd807e0f320f4c04f03d1047601d811c87bb01441ee43df80a20f7a1edc05107b50f8e02883e287c301441f0474f8e321d3a2dcc5950b711f8e46787e2908b233c4224859919e) (ReplayFast.packedGroup 6 0xbd40a2811aaaef37343c8882104860dcc1a48dd0aad304f4ab2c0fd0251558e1ba8dccaa8f104c28d538f8b364e3caa383c518ca55762e58c5ea71f175c2e68c5d078a32526b4c6470d760e5c39f938f1ad12ed62cd8bb397662edc2e88bb4a71f1b3c2cd86c30b3e0e8c15b82c129b14a4eab18e8307fe3a62707d565252638126d4c2fb2801361634785e89ad3191c35d83970e8a158c2ce83d50c4255cc39f859b04861c9c138826d030602dc0c48d911ad21d9c2f44d6f828635e26b4d5691ade55546d48d691c92360410c8d849b5304ec09f81431af2357c28d85112a0e104c27d955a9ad355746d48d6b1ae2359c6b495190802013c07382eb0f0220741ba4da99b0a022c04382190a3639026c2c59f03b60bac6d4938f01fe03f46c24da980aa482407d938e9b231884ab986cd0d9e1aec02b831b24120c5418f81129adf55747338e231c7236a46b78e4f0416039ca8c814301fe1004175811b0f4a470c027804d1c1e0c7c6c855698d9e167c35d8333062a076c95c808b010e482428d80fb2ad2396aabac7a5023955a60a383332ad20dd440e87a3023635e2ab9c045008209ca9c7d38f06e955ae31086cf0b3e1aec138826d2a2655aaab8c0e12adf024c057543b8b3e50eaab6c1510a3555ae18a81daaad3390472d82f51af15506aa08bbcaacf559c6b782f31ac9559e17a82f71bf1559610382011be1558e20184011cf534de07080e91a6d55863c0877d0f1a51963d09464aabf11741ea555d807600fc6b8555b8c2e187c246555986165462aabc04f00963532157c671055d5556aaa8e3303fa386aaaac20b04023822a91c4092a45554e6ee95519d1e161c753554f82a6102428d554d8f6204aaaa5c6912611552644b881306b1551e2cd8c9d2a8b323c2e58c96aa8730cc61785cd185955062e58bc2aa7f1e54064553da9061ef2a8cc59f2a3154ee8cd87faaa7338f471d84411a5554de2d18dd2aa6b04fc0954d9580a201346ca553381ce4942a98c0cd092554be6ee952d9d1e1624750552b8b3e54a610d81daa5cb18d41e292e4aa4f15a4261852caa4b16741e955238b36167427b83f4855f09f4157552188ae547e20683d085870b0c1108696aa27010ca89551d8d861b3c195551b881a03d422c84b6a8f303d4a3c55198432076aa8bcdc71b7a0bdc6b05515842207daa89c10b013e4822927c761249d544633385810bd5543e32786f123d92fc62b68bf0a4b7102c92d5509809a5424784550d8c1a185414f525b842a496aa85c3b307a554260288f411e9e541e0a684ff0812145a8e3c149238d54160da81d6a84f130ca1342e785ce08f41ae55038c9209caa50c6d92941540607b83a8a9ff0e9c34983a4a29305cc2af9148a2ef1bc48bb858ca9fb015402981ac886705e4219817929fa0d92219c6d1086553f6312823d047e22faa7dc3c5297d524ea4988baa9f3109c29e54f78432077aa7ac02f03b553ce45d870ea7431be426194f0a5634ac42a993a0a64f4c9c3a554f18a9a4cf234fc89d0d3b1a7c306869ca9df473429854ed8dea1534a75c72b29934c2c3855215a99219ca430c861119510ce2a28433242953a61f987030a09203637c880ca9cf175c38554e582f20d7a8d8c59b2361538e1dc85a4a7b31c949ec54e191be537e43a870aa9bb109c90154db870a0c4aa6cc1f70651535ea4f85a6a9ab15fc09c8506a9a7038c15680af23161fcaa68d49f0e15533e8f6860306a5533643a870ea9971c34a64c875114d531e22384990d29531644b87c8a987500c8f654c1a50e21baa5fc5a5088e52f6425888885db0bb43c354bb8436077aa5cc41107ad52de43888d50e6152d643d858aa9670b6436954b18c9e18bc24e8672a95f089c1a954ad8ad649baa55c2a50ce952a61dc846aa94f525447054a590fe2292a18d43111bd528e2eb85a7293e1c32a50c5d70b49527e43f88bca93b455c8f6549b85be048418a549984ea09c40e982350069525e2e585a4a92b221433a5493a2ae1d2aa48c6e306d61cb28bbd1770e95523e8f0874aa91b16d48a0548b8aae1b843955489a9122ab42a68ab4a91315242ab8acca90f0a140f1548581b606ba9ddc4230cd64eea236c66505391196236861308c951ce08d833910121e9a1e3c3f9075e0474a3983c6803b088400e54838f5604a292fc03901ca1dd200ec025003a054c92f548186160492a3fc4170bdd125641787b4891f123c24a547d8cc21d7a157c77f0ff20abaa3dc0f7096d51e622d84b6a8ef04a400981e2a8bb025ca2e9416a6cb157c9b254758c1a186c23453bb8c924eeaa39c8270f51512607f9448a28719c48a151fb8c5a47eaa38c3fd0f01479e383813923ce1432a37c7050cca07d42e0546d8c261894136546b8c8e0cbe3758744864f0cbc3638326a8d3108c234543581da50d2087c10f0da5516e07e945a837306e40ed546780d6019c03681cd0faa1e9c3c894658236003405753eb80d6019c007801327d5518e3ea8790a8c31e3405753eb815e4fac08e545f81fe0472a2ec7970165516e45a94598f5a1e8408e5457801a02c2a2ac1e70fae1f32a29c7d50f4d51460d881e6a8970244a254797a3161e5a9f9c11b27e604aaa27c2e50069513604880c8a897031ca2587968f7704140af812b0f5e1eeaa25d18b0161512604980af288f057c3db8788897f)))) (q (q (ReplayFast.packedGroup 6 0x59be2eb8d0888bf1b142a2445588aa117c313566d910a19dab35c4bd2cd54b46943920125a1528e31594a2acd710742985669881e0f4ab33c6510ce959960cc80f3258d598e37a870eacc30544092565f842607dab2ec61b0a89596e2e58d0cacb352949e6446d83ea11b29f1c70527c5595e2e88cf4acab12f4298565383e20a6a1afc16906bd5946318825288d3119423480470851593e38d84bd115d593637886f918f1492e335924aa6372034261856f26362372b25c221081617cab24c2c70c861a6a950c6590d324a849455647a09e0934777534784624d1ab22d287110a169c1238674a37b07d4382946f06521724199870c847308e48de5643819a123ab20c0c1032958fe31986df0b4d58f621380c12c77192423549c78b36271c90442db85b64c12b1cd50f11be21d42eb86f10e1558de321823304d958d6a18950eac671b6436f8ca2aa931c74aa456318c9e18aca8785d7294d58be11292c0853b197c11782b90c860a7418d826cac5b08bc3218626a5fb10742a992fcac57194432b8ca08eb31d0c3a0860d0d6e1d62b14c6350c5630c2b13c35b0d6614c2b12c3a9074e0a9419994cba99619d2b11c36f044a0a9c8b892c12c431fa446b561fa92249fc9e454af85a60da4a57557b8bae55ea8c0c57f23015876209959a877f050c1df4303829e0c0aab5c60f2ad536463078d90a8e70514a3947358c8a1cd29abc55726ad4d6e2b6935aa5971c94965544b81b2512aaf0c6e12bc1572e37895ca97e315ac5f8545d81b25172b0dc147290951fe110947ea88317f4a2056198ad24a0293ac4bd24e94c36372930c8fd719443f554db867a536aac4c1452b11585e06f9416ab231004ac840b381be02ca6d4c1fb1b510b0e32182c29127154444953078de64c1a1d8c597076106ce2cc81b28f0b16643c255e5872a5792244c42d091150060fd9400a94318aca505481829e52029fbc70527ed585606c944ca7ff085c9ff541981be5062786c0eb1e194ece31693b2a7270e2c9c948b98dee22e245ac13d116922ce37b88b2aa7f037415987f1aa7e1fc2a84c04b2a11542e202950aac27103ca92547d8dfa51f280fc045203d57a633580d505450b7e16f95e8ac230ae49df560f872e1d0ab06c35111ae1cba8ecc4270abe15021c9c39323b1205e40b8358ac170e3c93456098cb61d943808758ac0f1c142e35605882e146a46cc21d11b1580e10b81d6ac031054348821f0be557fe2098516abfb022c042825f27fe00ac06155fb8e061712afcc2010b4606c40e755f78cd61242afac6430d3157ce30e8625092d519e000800302bd14fe29f91bea7d74faca33544b888a512aaf8c547032957be306861d04d957b63fb87c2822303d4088519f843e467aaf5c0f7043e1a4416755e985ba00d2af3c65d0846190431346ff8dfe4a32af2c563065d578e0b7816d241157862ad935cabbf155c38786ab09b157768fc8676a9b70b64a6d42a18f2a1eac063800d02510a6e150861d0535576e2ca864d243d576658991451835575e3a087430dd602b2472c8e52485575646992870b51574e17092fea92f18aca4b55d1867a46eaae7c6bf065557363169490ab971b5c99355c98cb216faae3c57b0eb5516607e9458ab8b1d94946411188b2030a087c111021d570e22195c18122036405855bf807e0ffc8e155bd88120232addc03901d2567e09f959e84eb10d4ad5426b84d6185413a43bf8122019c8c587a101620efc08e55b9892a0f7aadbc7b110760f6aadac3af07b556ce0c48270ab63054c20b8516aa7b54f40d755a5ab4a046aad7c3b3080a0f42ad6c0e5088202c2ad5c093016156a637f857d26ed5596110808ca8b304f4a2c9564ab4f0364a25526181220364063433b835e498419d55a58f421efc0d755a3875e13a41ed547180a251c200cc01900420232a32d18b28c9568622280b0ab3f0134931430d844217ba181c12506060c34369559d8cc61702acdc45907ad028e0a1945e814302840518626ab33104c0a684fb0a25565e20883d2ab2b0a140645505841e5412ac9c7c1035d1e0e01d8782ab230ebc2da83dc8167024422080b2ab1f11cc23e8626ab1b104c25b546b872651aa920d58d2482155c2ac8c2aab1b153492044898af214f214bc4810912189a149c293052e189aac5c4d7078d114e07a84530146030aac4c0ff05ee046aac3c1ff067156163bf958390120ce2ac0c08701160f4c0188124aaff07ec0d881d0a8b704f4a2d519f81ee467aabec0970191559e0529208a88b015402b9444aac7559c6fa8e3905f635aa6abc0db1aad4e3e3388dd69ad3191c35d83970e7e1d14310859d0486158c1ea8d692ac6374c9c781892af94e3e6b483971b9a558c32386bb0e8a158c39f8d612afe4e3c17582fb05ea36f4a8c8dc6aaff16741ea8dd30c42090c0c1957d84e23484abb8dd70d2651ec2098ddcaaf7174464555778882039405a538f9ad2191c35d83970e7e18842cd938f1bd23614136821b0bde105c6ee538f872e063c05b8d691ac2368c07f86470d761d142b1859d07aa374c6e6873f0d9e090c393876706ea4e3c40e881f176a1e8c3fb83190236097c6c8806900c6370c6e08dd104f60ab2ab1cd690c8e1aec1cb87450c42090c3938791104255dcabd827304e250ec1759562aaf7060c6d155779ad20e5c3939576aaf3) (ReplayFast.packedGroup 6 0x20416743cf89660f3c23151db8c7a476abe2c3450686227404684b50d354e2e2c9938b26990ede1f683b6af87015402981a2af83011c020846a8eb31d8c3ac5777aeee543ab92c4270aba5c9435e853caf7f173431b8886af7b1584bddc38f2f055ee60a69604af6f0e1c18a53a991a2232c458924527515ed60b59408a69f4d3c45e57b38db6539abd8c22706da503c93f8352a9a3175ca6894a0a5eb1b6c97a57af8e2e22bc45888dd11a2508aba9c1390e0e1af435f9752a4231bc492a48a99152484440657ad8c9e2032b91c71b0e96237cb9188dca83f1b6c25d941eaf57166c2f48ec2a52f4a5c96056c58e0a5b12bd4c2d306015e9e8e381a6af4b0ccc1d5488783964f344438300af47542c23157258c8a5c92a9dc2d3044e072c1ac953b06015e861e29108af3f1964382974ea4a70afc92950cd8dea4332bcec2d30de250fe1cc8657045250fa866c6db09761e1c8665753aea647aabcdc83d100d5e660ab8194a2fb0e3c0b5917c865f0e541975797916221b429557958bae5e4e37897918db65382bc7c0d50cd6492c312829eaf1b1c642ca865329895e2e46f926eaf1315fc0d35787a3d65e162bf9752af0718fc3b38742af030a9cb2cc6510bae596433a577fa03e0c9abbed19b11015dee16c833d06515de6380876327054e1e19e9386aeef237440794aead5b197c39186412d595dd61c59773858e0ea2bb8c16b2edf15e48bd576d857e0a6abb5c5670e715da6170837b25fd04b68f2812caecf157c8b957658c3a09c2a7cc55f29f1508ea11872aaec705ac2a05761858e0e92badd75b07490cde36d83370e1d22e62e688b8aebf15d48af575d8c8609c2badc2bf0ed116ee32985ba86bf0dec1af527386da089c31d9272a6cf48643bb93672ca95d66199975787165d5615b83a4a46b0e64b8b42e7aba60b9c0fb417382e648d2ba9c5092a9e143aba8c7012e595d3e37a84bb069e21d4275932d2d395d368e3818ea44f1744b5892270ce958f62af963ca81f0db4a07560d86d65832ba5c2d327165242ba4c22f056e11b2ba3c1392ba15d163158896ae87084416753b3a7661caaba0c6bb2e7f407c189573d8e0e132409c85750a115cee2ad92dca2bb08a48ae544f85c6513a9cdc63527355ce62b0946a8a8310b42a057378c7e1d8439e45418af215020b1c57502c55cd629e81850a8915ce26485730a895cce0b99162ae6301140218318ae5f15848b9572d8aee4dda9cdc333078a1b6c41a885b27360704188811509c15cae46a92dca427484c446572981aa0a6aa63c635078a107432d863f249e159c446886f250e4804a6391f2a97352e41eb840d0d29531e2e494c6ae4f21c444657258aba1d12b91c8b124324ea2b90c65d09561a62a20c71928815c7e1c1918cae3b15bc999571b8f2a032ab8cc0d525755c5e32b91ecae2b1c14945549da93a232ab89d1c70655533e2b3926ea883181c35a88b106a2237ca6746078c0e510298ac5cd260e4c5445c57118aa21caab06d60d116d58b632f962cae1f103c28d413382665812b86c641008e0104b82437f82e60dfa8d4c57b0bd519a6390866923515c2e38095c6ae13168c7f9570187225c02b83c57b23b305ac8ec56ad884e157c9ac926d099e1344b568626a8d319042559468ae0b12acb81c42308cd5c0615c822f24915bde09396f6adff12ac211933eadfb10341eb56fb815609aab7cc58921395bde19991baa7eb03f409e93f4adeb16049bb56f3824e13b2b78c3832ba55bbeb3f846aaddb0a94b75c1c104d55ba633085bea83f1bd4a0f969cadcf103c1eb56e58932123ab71c5550db65a542eb96e1250e1aac461870aadc31b6c1e292e32d291d363a6888cadbf5634209936aa61b12f49865679897659e2b6ed30718c55b6e0da826eadb31724b4e56d78e0a0ca29e2c59527895b562e68c62ada702ac0ca56d190b61b84b67c3c509b14b2e38392caad9b05a41bf56cb8ab6154462856c98c3e1b4ab63cb4b03ea338ab62c6630b7d5b0e25d96868f131dac3c456c18aa24ec2b2ac5512ca95afe35e8542a40b05e490256a9878a5aa2b5ec34d11615aee2e4946ead73015c02c85c68fbb078c3ee87b0ace71934b3941bf838206fa3dcc7ad0f720572b5bc1b503ed5ad632685d10de616e2250c4a101c219dc300844aa7eb4fd409456b381fe046ab58c5d10de61c32b57cb0527a22c2ab43c5952d0d5ab611d823700695aae216924aa5c34b842d456a989be4fa408a80ab031d5a9e08a84dcad4b18dc94387e72d4a094c1dc80ab08c95a9631b85a4ad47136442f87caad43407c188569f89921b4a9f4c54f27d15a7636d968ead370b8c28656998db6598ab41c6db2d055a5e3048358a4d719ac9355695878a5282a54c41b29515a4e0fa8328ac9751bcb259144abcb1914af25691a24a110477a568f8dea1c2ab46c6310396175ca5185a70d5a4a72b45d4a1294b52943395689815604540cb4817902e59aab43c6fb11614e5e3f78885051619d40f09396ad0b07841998328ad071654379964ead03042c09254cd8db65332b35c54f2cd542de85b8f76a3b7153c20e91daacff184c3128272acfb0114020826aacf719a42f54439887219dab3cc6f509d9469e32091a6acef03cc06151dba3b659aab3ac1d304e542de85e84d7216d59ce2e88674ace3343c67c85cd1a09)) (q (ReplayFast.packedGroup 6 0x1adc1a7887509da5bdc3875873867a47aa918d2312cf150c63789431242161c615297ef867a5cdabcacc8d193a173464a5545aaf65512b9bc38707495b962e885cb19f955966038bed18224c345ee53df839645f29a1d79524214ca61c7934aa5b3484424e9190a49f15dc89c517d911a53049f64c1b8aae1b843789342982f10241fa429d87160a7260ad2f90412082c3864c018c72152c35586a125b24ba25fac54b23e24f7c3a788710d565fba5f3c87910ee48648ab97ef0d561d3a585c4152ac925ee21698348e931584994401d803a2fd44bd8c150cba1d242b385810af2306c60086f909864bac20e854b263621b49228657069e21dc58580d509d6162c1ec849930ce189415f829e92ef162c1ec96e48e9325ec4bb801d17ea1d2460d856d182e30045f385110aaa15848994c17803a2fd43a48c1b0ada305c37a897b25d610742a5886d26360d3c32b925d1616049c39c4749803a2fd460a89770ec2493c35b973722fa30042b48748a2fb15844bb4c15803a2fd460a987110ee455c60c917cb0e325ec60a849d003a2fd45f385550b1615b48bed511183530662b68bd78df249524bdc97717ae25ec60d8b738ec6611a4bdc97b22ae25dc5eb8645003a2fd42b686f90e96495432b8c1509562c2c3b3925292f72f5c4bb8be712f615248be8c0092f700745fa8be7097621dc42b89770c8a25ec26c83b90ac62dcc60085690b16126490b4b7392ee158c322801d17ea5c1c2138c1b08c615b4c04497b92ee1ba4af28b7292ef30644bd8976a30b05ac8c2497b8aae2f9a4bbcc192a22306c00e8bf50df215b44bd897730e2162c2c6849901d261cc45d8c170dae1c2c3878403041a61d60a39262b0e7544460d801d17ea1be42b6924522ae1d2c300865711422c2cb558c00b0e34ce436b8c16b0df04bc1a0832ab0db17249e65213a2ae49523adc7650eb5479e2a6934ca0bf15ac999497d8ad6484a4bcc56b03d7490c44988dc803b04e42bf897912fa00748f3850d07da0b94171905e803b04e4383857f12f225f400e821303d647ac36882e50a1e0fb482fc035035b034c0b381ac803b61ac09c87070afe07dc17181b530da474c283850f09722f9c383813905c60cac0a98c012a22306c2bf897912fa06ac066808d003a103c60b8c0b0ad61524986935120be2f5c2b18c18b0db1c1c09c832b12fa25e42bf83e7035603341a0808cb0d703542bf9869827206aac33c0d509214d3e36d862d0aa24d3cb4e54778f5e1f6ca3b51e5a3ca55a2c32c42330c712ac231530f8e364bac261930eafa74e741b781cb2fa6234292cc4ab0cba4962b95c8712e5561862e4985fac7e538e93c934ca31f18dc21184ab28d21974a7180ab231d617607e8782b0b7107444b43cf884a0f3aba0c6cf2e81469e39191a6a74315ac9d0523b8eca48ea9f6c6e527d916ee37b85baae771b84b9d57058c825c128f9c6e523e55aae2bc96aaac671b94b1953cd8c6e4f32c1bc63f306d61668d2808d00a6123a9aac6dd26a9615e2e485cd0b7e3432c2ac083096d5fd615b97f4b0a717242e685bf1a0d614604185f2afef10742a5844aa97b112ca5e97f6a53b18dc9e681cb253947d61c591f4b09f15442ad8c4aa47715ec91d560f8c8e583ab74c6fd2dd15f1616397c4b09b0e2c576584b8c8a4f0ac24c4ab0919611e1c792d48bef17dca48584586d22bb29b7c57726dd610e3b2923a8943039c25058418ac65eeac1fc55d307b1914197583b90ee4b5ac1cc6eb07121d02985d30b26995f16924861d2f89527e2e692f5293e4992c1bc76727854c2e2e6930aa6d702149b5583581aa05dac19c55518dd485632685d1242960c62e497e8b05f1934339530ba6164992c16c0c104d5485690a9264b057209c3d4811ab05305ac0d253f381fa4fcac13c22906a55fb638197ecb04b49e439542b985721a62c11c0cd01f1608632e8490b03f126434c581d81aa068ac0dc6af25d160662bf917ab02f12743178676b02b193c339581381c2498ac08c42308d5603e2a68559154160362ab8a7aa9c71a6423185c929c5602e99c858aa84722f445d877722ae508ac04c4990b154eb632e93acb00f10b42a258058ad615349d5526b8e4649aac01c5930c6a600638e86570452225abffc6eb0e815ff69e88c48a9d315fca7445298d5e14a4bfdc71d044e18c444b54e78db2539abecc6d92fb15fe6a1a9677085e124abfbc6d90c6a169a1c9c64707255fd6117826cafe7035415b866b27795fc61c38afcafdf15ac97457ed87e6143abf5c65d0c8212ac34a83a10d315fa631f876725115f9e2418626afcb095c1308626afc7042cb3057e18cb2170a1f5c5e50e0619641f585bead47164c1e296a2afbf059409b81a6afaf02e40b38194af970f642775695ad2a175cb4e8c44a44f193491348b38ba222cab75c8d323f64a1c15296eb2c7d4d9e3bb936706961cba979d2f310c55ece43a97b2ab8f008cbe5445f8aee10b422f95c6af8b19041c582c72f8a5f5c34b57dd86a649fc39957c58c860b1c34b9649082a0e2cbe283aca50b1d9494257af824a021c0ed549daf5e17dc2fe949d0e555f6e36d83c529a15a2e2eb968aafb3175cb2257d7858e030492488ad2fab08c4a9457d38ffe0bf2be8c55f2c815f3e36d93f8af9b18b439557cb80e60492be4c21d236d4d2e322934aaf8f) (q (ReplayFast.packedGroup 6 0x473e3158549078a1074446849d239d46be37c971ca3535b345fc4cbb8b260db4bfd88d32551322e3279242919b23349624b1b8ab647cc93c87329447172cc17492bac9652721abc6b72dea0d5a3f6c4dd01d2178607f8591828656922bdc4bd2d510d5e375835686b7198c0f98493091a034c9b943578ed24e1a173c2e706ae33fc35b835b2e5a335a1adca2305ce0d5c67f960919ee18b464782eb0daa1adc2a8872b11964914ad493771972159c8d7961886af0b9c35e83572f6a335a1abc2e7067a323c51186bf06b61be41ab435ba66615bc1abd1eb19710b9e17383572d9a2f921abc5e105ce16445958a230daa1af41ab81572a22324c3788657073247b446e8777300a31fc9ac937f18590d5e17387ed18fe0d5c6168a230b222cac2f087170d7a1adc2bd835b26fd15ee1cc8c93235215ec0b5965c86b7232c8cd915704520d6c35886ad125618048f6972d192524ae46588d30452487cc0086511926582464647ed85ce0d5c6168a230b222cac2f082290daa154c20e872b119624ac922919b2c4d0d5e1738a230b222cac2f086d510aa31fc1ab836706da2abc495833d0bc20b9c2c88b2b14461b5435f86b706520e940f082a5058e323432891e30fda1ddc2a6872a92570b9c2c8892b16550d5e114872d1196466c1ab892b8732544464948558d7a19a60b59358861f157c1c380c126ca58f42068199061e048c162826a8bc30b9c2c88b2b144618b431c863b191a30b4557960910d60e146498be50de20e6406088ad061e17849cc8c7f0abe06622f0c157031d1646173859119261adc36a97472ef6582464581e1191a1bccaa293172d69164635b8a2305ce1aec35c97472ba2322c2c886390c7630b49dd8aae8b23194c9ca8be5067a04e463985910ada572a2c8c36706da5d5455742e78b22489c3788a2320be155c36a82e72e764e8cbc58b41163629cc19e93650cd21264c0542e78daa489c3788a2311a221d438792650aae216c9ee88d50ef2164417382eb0d7a1784495880b0ace15b40998b36901708342ab858b08064d1a2f0d2270de2234443a92650b9251bc17345919446489c32b86f10bc247b446e8777291618b431485fb0aae1b549d188e30ef223843f794230e1e499410685c920be0b9c17586bd0d6e1644bda8cd48b234a84945849903c21644145814701ce4dd22f0d2270cae288c2ab86f105ce16ac17586d5073232ec60d874b2672237c46e858b10ea1ddc932870f2916083420181470c5a178419c8855101532ee91386bf0ada0d7c65d578b85ce5d1e19e949ca9d3102c10d85f2a8fb18b4a454133a7a253a409997eca44f489c173947d0b02489ab9bc0c12e0946be2ab84bd112646bcb60888d0a5621e4468841f0b16216c26c84dd07fe03fc0a1982b07914736b3591cd2e75527635f86b72d25489e17386632d9a527409c9226a93b1adcae85227997a049c37a84bb18260b9c51186eb0d6e0cf41c39387074a489c2df83d909de218c3bb940f15b24c0e1638768a44f1bac8c2c68f0ed11a16342862685cf0b9c605c6bd2f6919a635f86bd0ace15b4a7c91eb18750b9e17395110cd2288c36a8c0b17fe334c66d86f30caa0e648f688e111be221443a8387230a33543169226a30b302c511866919a6195437982e717fe544466d839923da23743bb973b188e503c56280c1070e192413b86b7058e4614bbd4c0b8daa288c334951105ce1afc9818c0a85cf0ddc35b833d2ef60b9c10883a4a7bb00ec01f84e0a74b1afc1af538387da143a65dd87317e5302e2a884bd19ea302c37886570732527465d91eca6070bac379905f145a28a4981833d0ad24d9e8f58cbc997732ec46e53038de6155c981889310f222f493285d50ba64d1e2c6858b028e03a4ac25185a68e09ac0ea81f699e320843e24cbb8aa24d9a184c3090755286e35f98728cd319a450d8b4d16aa1bcc511905f1682288c2ab86d50d7e1af419e8cbb11ba238c3bb87792e764e8c58d8a7329f24d942b39808997749bc2b691eb166d286e3348a230aae1b5450d886119762d3c67d4cbb8daa288c2ab88610de61afc19e8b4f23d632dc25d856d2dee5e2a5a7c33d057e5cda513c65f057e1a6250dca2319ea2d3c2ab86d50d7e1adc19e95d1024e289c5ab82bf074a4f74468834f2cf2286a5a7c56d30d632d2513c6d50d7e18b439588cb22ae306450dd1eb196919a651185570daa1adc3348b4d2cf6159cb0495d119e2049c316872b11a20d3cb3c857d1969285e27d851090c31bcc31685d129d519a651185570daa1afc35b833d2c120ca40f08861169e582436a8a230aae1afc35b833d065207844308a1714361bcc17593a50ace19a443c88bd0b1a162c932870f028e03a42e985d52b0919a636a86bb0eee224cb9d93b319aa19a462a48618c5a5ad4430872a94471bac5118d010d6e289c2c0875e944f32ec3758a231a021d545134cbb8dd6288c6808c598d6e4e0a513c6eb1446340435b937694471bacba38b530cae33f43788c911446289c17586d50d7e1af462c918519761d2c46f88e310ea1de4932870f0b1608340a380e9080656128c2d177197715b4c398cba98b3151c2a4855519b2461462c550daa1a1a62ba3c6eb0d6e61dcba38cbab0ef1bac67e86f119221b5435f84bb0ada5bdc46f926f19e646f49f188bb024e214c9c056f78daa) (ReplayFast.packedGroup 6 0x8e652482e700c24d342a392a906ce2d3c40586eb0d7a1aec35c82392776122499a948906da2fa2030cb4f06ae292440586f10e8e1af446591570e9649bc32b80610a8e4cbc8f193358c82108c06a84ab2f4657da997c5470a9a122459451e392562d5a030c3570de2292446a877911a221d44699287101610d417382eb0daa0184387406b84aa038c1274061a65e478c035805f00c24d1a997c5df24f70814b1f51e38672201c41e91e30e15163e93d858f01ce0384129527b81d6039412951e38bba162c2c680e9094d2d3e1ab8a4905ce18cc40584350de20bac36a8b4f2422522c2ab8c1b11a24ce42c5887501d21c3c38581470bba177c19c979b094d3376ac187b2969f0b9c524863311ba29363bb948a93fb1b5435f89fc94931bac524835705ce2934b808c9e949b202c19e925b070a5d82524c80b06ae1bc437586bb0d721adc5248a4d0c82302c21184ab2bce286c658971d2dee2d2446f8b4e949b29243a3835705ce1bac35f87692e02339c2bc913930e61442524c80b086a0d5c17386eb0daa337425e86f10a925c046338a4d1492215c43b88bb09ba136496b858d24ca0f0c074814328453376405835705ce1b542a4866d097a10d43788c6710ae21dc26e84d925ae16340a183c301d206bc63ad27b094d319e922933493fb47ac199870e91730e64c02480b8d7e61cc4058c670d7a22e4bda83570dd631ec61a86f10daa1adc9208c8725d61074436931b0cba0d3c43a8653284e1c2c9968c989173202c63383570de20b9c37586d5181649049a688d1119621d48ab926f0e96192c32b88b918ea5d1c59348b98de24ce49d08b290b161c2c15f80d509321724a86480b86ae1bc417386eb05d61b5435e86b711725e2cb42855711a24ce442d887527ba1c3c50d85112f6a1bc4bc588cb22ae1d2c32588d110ea49942e4855720be1594405974f0b7e30e4a8597a090171bc4932905f13fa202a45cc35718ce19b4378874705ce1bac35e86b71816490445c8635078a4c34a4f8ce123c64cbcb168cb091731bac60592410aca1afc1af956530e622e42888c6121ee5d1c1cc8b2298cf0b9c37586bd303e60ac66e8c67261a5ed46734cddb056607c35e97b519b960aec0f83570de21d1c3758c31193e4dfc465915724de1d2c5ab97472e6d607e1ab970105cd33761ab82e70c661bc436a86b72d0a4cccc278cdd18964d341e288d311a2232c94391570b4a1d2c2e4864b2e9e4f446565809867a0e9ab42c6f10b9a5384937530787da123245cd26f11be21d4448835705ce1afc35b88b92d0a4c1ac02c229118d5bde1ab84bb2ded5cde3278657165945de32b9176ae031bc490895d1a806539aa11c5df1fb14e669e8801ca44f51bc59e51e38cc619745ab51a991a2522a5a7c6570e950d5e1ab8b4f28461afc8f1835f2351478e91382e727324aa4465915711a20d3c31986d50d7e1af435b92af165e61ccae88b3b0df2478a8d4d1a917d558b62bf8132a847489ca11962d23520db417386332732522c465915711a20d3c1b383570d7e1af435b833d30e657448f186f92ec22afa8f1c12720be478c2b697b5195d478e3a7938123c546a691382e70c664e64a4588d1069e1afc35b98732ba246a409386f90ada4e02b16c36706ae0afc19e83a4a8474e941b3922727320b9c31983570d7a1aec35c8beb06da2acc32182c72e6e234c46592872402455cc028b2f0cbe5c04b16822f1866106ca3682710ab20704055963f2846112ac02c6570732490c91591ed0ace325c099964cae6f27344e7922705ce1b5496f934d186615341878c84a7336014469928706ae4ec49cc8aeb244e0b9c31986d50cba602425582c72bea17242d283b92e6d60261ab865d300a234c900928727624e645759227194a155c173863318da0f149f691f30382172416383852bea22b424c80ab089d60169d89227194a0b9cbc5c63329154e6691393b1194a0b9c319948b06ae4ec49cc8c6d0c820b9c91386330d761ae446987e72f160ee4af384ab08465c141118463015606340c4980504aa0704baa5805a762489c35f836d06be3092bf6c18308c55e2e468885b2762489c65285570daa1afc9ae9873199d4a6608a9298a7334ec465282e7078a489c2ab86d527325cec67688d311a24a1c42d93ed26ba0704667916322e60e1c0bf9755867a0c4292dc6b70c8212ac211833d0cba5decbaa950b24b65c1423197eb03125a82baac6b72ba212440d0848cae3b197415f86992ef6496c14c8490ad530e649215689815622b2b2ec1572d11592e65793d119bd5076921874f0c065072b13c62509020a8aa4ec2a5053d508e2e4981ea76358241ab5399a69a234442d84bd2d9d489e3758357244e582468a52a1833a063a913c6eb25422d9491383992d9a308a9bac3b92e094dce25e83c50a9e137a913c6eb25422d9465186bf0d7a1adc19e98732376333409393730ade489a9b9c6f90cae1d4c46f834f27014a861ab92a10dd64e546118ca305ce164c36a84ab26e633ac25e842301aa492cafb85670afe15241ec8ccd0df213ac431834f2432593c46f93b111420d343008752a6e74a841ab84ab2d554a8695086eb0d7a5ed4675856f30d63332950c6eb18d60b9c65186bd261a489ebda8ceaa3c70e6459d42618af244e212bc2110d720c44b508261036a4e4c12b91b103ed))))) (q (q (q (ReplayFast.packedGroup 6 0xe2419e973f2ef54e2e316872ca6eb18fc9e15363843607621bbc2e100c20cf41bb8312a68310d42b2530b898615bc37c933c91b70a2446d5299813e00d2916c6332459496e391969ea3c75e0c030832f28d60cf430685c70625469e8a281f5090e0a6a8c7c061008a010c18b5167895a54c22e3d01f0b8e53a42e0513b85b261ca3d1c41d22b5017e3d1876f00be046a659c42330911bae00481cc86af0f0c2ee85a4861f0e44c1642e78182095e32496ee82e34d340e088d3250e58fa030d3b100c2095c3758ca7196630dc1ab83910182276c4eb817105ce1b549c9830f1666322489d8ca12c561534b75934ca2770e4406088ad038258fc2a694e286af018412b8ab705ce01843758257194e18cc0b886d5274a2fbc1b692a911a64a1c2d283b92c7e07041ab8ca1227632cc61b91670956108c1849754a2cf0b9c03086eb04ae329c31981710daa4e945f7836d2552234c94385a507721f9c8b38357194244ec6598c37231e0624b82435780c2095c1ab9167844e08945f7939516650d5e36a86eb05ce0d5c030817104ae61c489d8cb3186e329c35e916706da2fbc9b1939519122ccc2a691d0a2cf18cc95488d3250e1f9c44285a52ca219ec1dc80ab09325c0a89dd87100c21bac12b8ca706ae32cc61b864119420b9c89d8bef06da4aa44698885044e18cc0b886d50d7a19d433d864d0932326cb52855f191253b4b168c7ca27718549a04cb380c21bac12b8ca702e20d5c36a86bd25be234443a968f18fa58b464d86f300c2095c36a835702e21bac65394c925bd302e3219610969f1bcc2ab930a943706dc120430988c60634233425785ce05c412b863306ae522c46992872c7e070436a88d110ea1c54199855710b61c2c355929909b9095e12b80610dd6302c677854902e20b9c36a84bd25ca31bc3208309117a21645a784d914360ee4c324a1b8312063450d43098dd60d5c03081710d7e5a741844b4f8a9212f442c937509b1286e35b833d2ef65d84b50492ba3c647ca35cc8d12e75095e17386b90c66095c50d8b4f11a62344442887500c2332c0b883570daa1c5438583330de633144958b3f0ca219d415282a722ce2b0a5a7c2e72f161ae612b80610dd61afc184d87319a1095e17386eb06ae01840b8969d117a1ddc12b862b1186221437a84e30ed21444a45913b0bd224ac5b486510cea0a941844257af16344a0b8c25702e20b9c1ab8061234e32cc5a7841d0aa64d3446592450d7217249e888a118f932ce2e68c6319361ae625e854f2e765b44468425782e20b9c8d3863306ae173403086d50d7a095c6318ce319360f142ad948b14922344662885b10ea577c9cd842d0ae25cd212bc06104ae302c6444257a34e05c45a7855b06ae0b9c319948b11a21b5443a83c510b6577c1c3939a82e3215417391a706ae17342eb85c900c21adc0b88b57194233a4bc588d1069e198cc2993d107b2509c66541718c82215417391a70c660d5c2e685c900c21b5435d86b902e2338c64d9433097a522c468885b09b20ee432e84ab2bce5c1434c825924b505c642a82e7234e0d5c2e685c900c21adc945825719125b1c0b893d11965095e35b85c90cb216fc1ec928b0c820b9c8d3863300c20d5c36a938b097a1544a4588d110b6137408a84ab2fd61a6419e8256a71715349a688d1069e509c9e88c7ca68f425c2d1903ca66b1bd48ce51a785ce0d5c2e685d700c21bac35b8d13194e34342ef950b234e151c2aa8549169e33bc320842730c5469e1ab80610dd61adc17385df07b2175c68985c90b9a34348d38c0b19dd469e35b928b0cb201843758ca706ae0b9c36a84bd27a233442b49427234e218c4298b4f10b222ec32084ab2fd61374b4c8699022a0ccc12b51a78dea4cc22efc5cd0bae344c686865930ad05c60b893470d7e0d7c38b84bb06ae1bd403082e705d61b54604855110164e2c468885b10ea5f3cb4e96990202177ca394171a68e09dc1ab86f505ce4cd4b4e94e70b92018435e86bb0d6e4d8c9ac817113262644610830f0cb24a2c8da91a6a68f0d5c175871709761bd417386d5268e5a74b4c85df0aae4d349c588d105ae216ca3997cea68f0b9c99ac633149b293445e4b4f85ce0d5c0309335186e1bac637978b0d7e1adcc398c4509761bd446988d1250e0d3c43a96952d3a5a6463485c9066619642df8b4f23754cd635b96f4a65f1d9489b51d18bae194415391fa966b474492540618d7a5ed4030480b8aa24d32030ca1b00c215b44054a49878a5cec99295e0901701842b38a4901aa2cd495d8357265e202c37882e70dd649042b5930b2e8e32aa59aca4906ae4cbc40580610de20b9c2b5856d0aae4c2c4958caa949301842b68357265e292403082e70daa2cd41cc942c966b18cc2b58b3528220d9c1b69639157232b419e9760a65f4cbc03086eb0d7e61cc2b68cb0a65f15ac03051e3a4f25cea5a7c1272f9529269d280610d7e61cc5f8430986ae0b9c2eb862b0daa0c24b12480b80c21afc2b5856d181661cc63845218a8e4d32244c39923d908e61cc963080c30d5c52482e70c661d1c37580610cda193c3b495cb06ce6022030cb4f14920b9c35e806125524d3411c932f06ae1bc452486570e9623842a38b4f05ce18cc40585930dd61b5435e84890a425b342a68be28a43151c1b6980129125bfc641852129e1) (ReplayFast.packedGroup 6 0x3b0ab68c59b0bd2033c8e2833d2a323814b1286210c1e1aec9e98e6727fa5b44b75873f0e8a0e8c0bf8e751c6636ec123834915355bae68096d383962bb2b68ce670c42183c6b4827314d2309ca8996c99cea0d246dd56a585ee51cab51c6cf0d765eda90ec61f0c1e4872b50c54d19c55a7e36186cf2e2558960678727238a5892a8ac59f0b3a5452b4ac2f71c01595ec1285a4ac730e140ec56258ed25eaab08c2d306d60bf271ace071c6a09246a355df9c0e392c17b8d82aacf085491251c58b364712a8ac17524d94e3e2b48cdaa62f0e0c00e51c5a38a175c2e58d0aa38b166cb2b8cfea357167c12e8e39842e0762683cde9271e370a528c1cb15cd201e16986e7044e072c96092a305f9173e70185a31cfd033e67d859b1a0e1884307859f019e4f4c61095e1262e173c19f833d2ace076caef45cf99f6294452a859b1a0e201c71c8dcd1c46399c106814701ce17342e791c4900f201c5e3836906d62b9c6b48d12900f33ec2cd8d07100e17340e948078d9e1aec18a82eb0c1e37a47248e33028e082407391ab100e1fdc15a836d0496344c6a281890e894c5e98b8621019e4f4c6108cfb0b36341c367859f0d760aec15b81d915ce559c1898bc706d24a5298bc621019e4f4c6108cfb0b36341c36186cf0b3e4c5c57395672a2a0ca2ab3c333067a074c5e386d90b9a0da4169929ca62f578431080cf27a6308467d859b1a0e1b0c6b482c11a264894bbd8bc703a60dac2e68e66819f166c2f48cfb0b36341c067833d03a654645e385cd1c0a072c1c58ae6819f4c5c067808b0812104c52b8a530d86185c30f86cf2a3a0ca409a922524120344248531799f6166c68381d316c7173475545b9821a559a067ca5714a61b0c30b86210d9e16e45b1922506560534067808c96c71b0c36783288b7333ec2cd8d070d861b3c19481e103da2d8c32a81d30de61b642e693170b7157862cd85e8abbf09b457355d785ea0bdc82455bd97962bac9e68cfeab070cfc30786210c2e4f4c1ce86970d36559620a939aaa1b2f2c5dc85cd178153ce6508ca50bae324a906c0e1227f050c0d740f1882603c22ddd26f241a16ea817d02f225a161c89f549f819a06aaa17c16924414dde2c4912aa44304e4bc452038de215ac2a486db18ce53ca8f1c4c3285d452636b88609a231264afb4d0f8ece1cf2681c65d00b2014c2119220919f1bcc46746618cc21bf4b5c4cf780e601dc28b4ce58cba184c2388694998f1024209848c993b492ca20983498cb19742168579091930762b6856b19592d7e379949e93d3015402c850e8d8b1b142b38b5f183a05e42b394fd086615b48b189e88edb1db40634c1d8d8a30842b6975f17ed2f0e0b592028d8b05ac2b394090d8a4dda5afcc2114ae294c2194ae380b256f2521c6250c2a5f02520c557226d14be1bd91488853191c3a241d383a63394baf84288a431b942aa96a2885310a40e9857919c910a6a888d11198e15b40e98ce5193a1444214852122661554632838f2e491486a888d110ada10a40e9856119c910a63b4913883a755946878d110ad614840e98c9d0ac63194446887111c649bc6818a4310de4a1c1cc8b5f28de17248f98cf683a7343c688856b0a4233dc2978ae3193a290446e9219111a319443581d308523072520cd0f19ee14bc5718d110ad6290c93792371a0630741cc974916bd14be290838f0a42343c688856b246e30742978a411786072c1b48243193a152482481df0116021c28d90dc948b1c142e34a419a220e549378d030e0a0b648f1452fa46e30746878d110ad614845228a4111c2237490c94f917865794632854b083a4bacc01852f198e575c5af54f991be1ffc47087e7250e18dc11382d306d21b9c0e593cd049e0bf403583010b52100410592ac9a1f14845b98c9d1a1e31949868cf69a1f15a468745218a4215ac2b48d111a1f56a466345219a1e1534a7c8bc32b062b8ca888d110ed248dc60e836b0a420e64a865583a9f22f0c687854d273a232c92286e32b062d7ca888d112742482c66395d782ae6062ac1c36f0c761b8ca888d11255e559691b8c1ca9f3343ca8894f91a2114866888a4323d21482a86d1f516bd53e689d8c9d235e331aa71c36d044e0e64a64c65709814e3610e82ce948f154c96e487f8d8a1b44c374521a71a1cba0e9d237183a23742908ae303a6089c46e880f11c21f9caf28563071e2f0c169836919ee0d6431b81cb02ae5b4c12a4429b08e1d8c688838f26961af443f95e517860b4c52188dd101e52bc571939316be609c21491ca9487490c3a7922b0cae1be46818b5f247e331a43fc5670ad653e4672442982ae148406083670852343c2b1819488534e4c5af86572fa233944bc8c9c83a7343c9c681d30eee10a2290c39927262d7a214d2a919ed074e3bb887f148e290c1b3836d06d62b8c5e1833d0c92030403082d929360c4c67b81c103a618cc2d48429077214842355441880e0fd2a1ec2d30dc65f722a2c7232d921512a11c4bb0df25102a08c36706d2575a3a9c6f70ea514ee362853b0ead4eee2b09838a67712f499d53b1885e034c24b53a58b265d1290ec0b908d51dee2c98633243a4aa2227c77b06b1112622785f908914e6e2cd85eea3db5cec93c93ec8d4f4a1c9e644c1898247b4353943ca3db47b435084c087271d8c1c9870100c2)) (q (ReplayFast.packedGroup 6 0x6c46fd80452a3208640ec83052692393cc0f8d5301ba0364be8581f80aa166c2dc8dab0692607c00e41e7a90e079c6a9981f8b6a121c73c42c9859239bc0a58055009e1f64c0f8dfb0362521c0d08d52b03f08842cf8045011a55941fb8e7b0efa039407597d19a664ffc713530983fa080471397d11d050b260a580550b360214c0f81fb03fa08046fd8e271d060b24984581f81ae0214027859b0efa5bdc1868e82b0071eb4c014c1789c6166c2ce84e91cfa305c73c5805863e600eab48d92b003013c100877cafbb013c0268e11063e364abe8c59b1b0a3a12b7bc3f72dee0ff4be5cb551cf15f0636786bb23560c54a1d526787ee499c94957b78286046aab3d1d7048602baa6cc1672411353e06d80e71a9d4a2630b860f29b24a24ab38696a513183c9449253042a5592bd0c5cd0b96074abcdc0e7035d5df630b862100a6015c15157618cea47e49c55755a31e2582052c0430b3e1674052810b00695d1e11397dcae8b1e54ba0c7bd035d49c69388c27308a2f32b9fd8610d315c4eb898dd4ae3b3aac2018e8eaa431674a9057139b8216d46f44e8d9d1a3b0aaeac6330dbe57549a656f7880239f26fece790b4637f2b77c24b049a37ca746ce1d0b6a3a32b75c5a31c01582e7618e850b46381aaa5d1c51bd1294667d8a51178d54de31086cf2a6d201e2cd84152a95033e06788070d76582ab6ad3cd2efa52bab68c41724cd5b261109564a4cf087c9cd51d78b3e38e28c3cd33088639ea5a7cdc3048e3732403cb4f100e088406786210b360cf42f795652a32105c93391d727a6461c9388e5aa4cf185c307839d073e1a6a8c3cb4f067a2f34a8c80cf0c42475c9e99186900f2d3c40380cf24ce5b5419e96d12d92399ab6acb4f100e033c31096d5067a5b4473393d324e15b565a780cf0c42183c19e82c72da254641365267969e033c93396d18c2e183c1ce839f0d2d499e5a78807019e18843678e672da25464702926702f60d8c8eb92712dd62f32938d6d524e1475e310860f23ad5b561b7836d16f5499e4038b4f2a32381473386210c1e3514139824d15da2a249e99266ada30cf45a756c9aa324ff45e656a19a5e393c2208e54ab7b4a6c484556b9a42370c1248dbca9bf07641828270a6cf105c9cd5295842248928c3d6c9184d2d3e4038b4f252a461c37182eb04861b3c8b888d311a24a1c43a93cd2b7a5a3c9b35187a52a033cb508b4f0486461c40386c30d9e166c5318a672dd638146fa8df31b7a59140a380e70652498c10a83f70bdd4a5694a956b252a201ca6f565b9c3e37d41248d2aac8b08141048df2a9b3166c2cf94d8a9bf0e1c5dc86df0b362f041b392a91796234437994de969f4a54c268b4f2529536616582bf03ed2d3e1c58ad90b362b845758b4f156d4a5636786c3019e596c1d251878d861b3c8c3831b0651461e067859f2daa5364a228807019e185c30796450d324a548c38eaaa52b1b0c3679294a9b31b0c3678391252b407c194518788261b3c35d831502a20114310860f04e2075407a808c8593167c0228217059207625aac59b0b3a13fc1fa4a2d9be2168c7084a298aae156461b4807900e172406786c30c2e1b3c30792952da21a645aa8a29082612c48c389509453172430780cf0c2e5b4434c84af16aa5b4494a8cff100e38ac51496ef12a128a62cd8cf50baa174c5168a29019e19b436186cf0276377407392f904ee5362b77ce410b3633d42ea85d3145a28a406b98751bb92d56b6892951456201ca2286c30d9e022c043851b1c560cac1948e71026a07b49048b5504fe034c6ac56d1900e5b42b6ac217058e076294ac807252a5b4606796a18d861b3cb2dc2cb057e53669128328a52b201ca6c85c9019e185c3078699252a104c36186cf23d661bc28c54cd947a173452e5295819e172430786170d3251142ce9295008e10341e88457299a1734750859b2a2a5a82a66cea10a9a54546765295819e172430786170d3212ac2cd92950b36578c1e28e7ca52b5b546364807a9b2201ca6685c90c1e033c30b86970c42166c2cf833f067a0e7c0ed950d04da58941b79294ac4b2bac2e68ae0ab0745c4a488a9aa99b201ca6c859b19ea33fc37985c90c1e033c30b8697066618842cf833f067a0e7c0ed950d04da2b648b888d1299a324a403c33329b2033c2cd82a5067a0e8c1ce82c72a1a560c4038ad906de39aa403d6250b9a00744038ae0ac4b2bac612880786de201aaf1cc9b0b9a3292a9bd5e306c55366680859b1a1a173468a51c5aa6e36f2067c0cf238a5362af0d65b1a015366b68859f29b20bacaf08e492c4a35a40ee8e0505e60e3c7335625ada2578472494d905d6589436186cf06520c6c70296eb05e60e2c73356c9add62bb41b48df8a9b3166c2f494d8ac8b5114367918f0c42183c2cf86bb070e0c4ca4d9363241202dc13854d9a9b20e3ca6c96252ad70e1c5e654d9ada2589436186cf0b36167c35d9645179a0c4cb7781d52ad60adca6c556bac4a18849e98c271cce5b44a22956b2d915bbeb6886cf0d865bbab22ce672da2033c36186cf1ad25914b77d741065159166b4859b17722f045448bcb0c56193436c86f32c8a230c9328b98ada35894067860f0b361aec19e95190bd2471470296d1179a35a454496ef1cce1cfc12383a31c655b4606791c50b3617a4b6896ef873e) (q (ReplayFast.packedGroup 6 0x1e7cc0f5309ac263772959c221236d4a662cd954117694726315968aa34704f49f951878c6e0db49594e8582ca5362741c13d30b93a063ef879c9cff185c30f84909cf7166c73d4e7d881a549273dc6912391393e2ce95969c7716741ea4e279d6a3a242748d9c819f0e640674e118dbe18ccb2b4dfb9d4e3a1c2748d9a9ba701540868e109b57024493087978f2e02ba6c9c61f0c2e124a6b8c40916a92a9e03a807727350b26c078aa6839b50cc64c854919c1004e0e680131ae2010c30f86cd0c42183c35d82c900aa04240ce81a1241202a405c8189030e39fc2a18dd28593364c6fd82c91b5537ee0098d7100861b0c367810b02ce483c9044dd38e8a4902164c1cd1ba60b246994d5380a64e9a699c13f020a54f260bc7ab2e810b2607480db059239ea403c69328f51ece13f953e8bdb042490442b18d1a17a20e6c1cd002635c40f18e7c814b014c05242af8b361674a2041e382a2551a0e6ce7b1d02161c6e940138026078c71d81150412081471397c11bf5004e0f1951d0bda39ec0f18e3b028a00ec02a8c170f661e9415888071aa6012c3be918b0f9e0abc6fd82f72b12046c6d580fb002607347088d332b8209348c397d11c9d38462cf859d00824a62157c5ed1cf60ac401d8c1703c638ec0a288071aa6012c3be918b0f661e9402a81150d9e167c2ce86bb008a0abc1758315023603ec07f80351b56027c69998032b810abe0f181152f82389c0258e3b028a00ec2cf831b2a5607747088e8304860aba403c5ed1cf60ac43d987a5182e01540f18e3b028a00ec2cf88071c4e3a146fd80450b7236ac07f811b05d60bd418d952b03ba393c7088e830486099cc008d33231639ba742c7b30f4a201c71385ed1cf60ac460b805503c638ec0a2803b05ee562408d8dab000e004c2dc877d00821f3c69982490399201e0f18e3b022a5f046fd9589033636aa3d9c5ed0f66201a73cc211052a4892403c5ed1cf6305c0f18e3b028a00ec8e180511cf2201c2048e7c900f00ec2f68e7b182e078c71d8145238601444034c1787ee0fec403d7cb1cf917b64038dab01fe078c71d8c1705d617b260bc1e3100e36ac07f8e3b182e17b62f694729cdf024c07180ae982f201c6d581e31c7617b40a2811500761b0c36686cf0d92167c35d82f705ea37ec72780452f8254ac95c81dd0636099c7138e830486384469980e3009e55bc3c6878128e25bdc73c84772599201e6e981e31c76051408a880701ce038406d8e271a66354cbe080410302014c23d85b92ac63a046c98c1727e5201e0f18e3b028a201c0d745ed8b3607e410682091d06389c34884150bd9201e0f18e3b0f821f0c3fb82131bf639bc17588069cdf078c71d81152f82389c10481450076167ca9581dd06363a0c1218e1128e20ab473c827d08ee354a403c1e31c7604541098dfb2f82389c10487c1100a051419c47d9917a1c2a109c7c1100a051410282f70671079e2cf9363070a54aa0f1c59b03ce078c7138dd302865e6c3e082131d06468c74242c988f6354a109c1e31c4e082c6e980e702865f7401d87af0f025bdc3ec41e38426078c3d0859f059234cc020809f27fe06046fd8e4f05f6374c0a1811b01f603f490480551b250b260f1918b100e0b246a98091015e090c8eb8e6f1bf50b2640382c903c64d246fd8dd302865194737c24d3009201e0708dd285930baca8c8dfb05f66012109cdd31b56084c69981e32316050cab88e6f2ace0b2472742139b5603fcbee81e703c61e846e9814302360baca8c8dfb2612084c10182071c4e201c741530983ce019cb648e832dee0ff43ec8e790f621e6c23b94171aa539be07f81e30f42046c17582fb2a3237ea109cdab01fe078c3d08dd30286046c17595191bf60bec727821305930e7471342139ba6050c6d5803b01ce1e043cc82131aa655f413f8e6e842701040f381150d9a1b3c2cf859d00a6027401a81130296551c73e41e7807639ec16482131c221ecc9848e271ba6050c73781fd009e09ec0f392f8aacf167c1218249287237ea984cdd32612354cc128d330122078c1098e110f66013c164918b0076050cab38dfb03f61e043cc80c6b04b0e742cf93ff1bf6084c70881e30f9e1e8472782fb1b52090cc15809f304960ae30f860f2cee118c0c198259b56374cbdbc0ff2f6d4c260f187b30f42014c9a48dfb1ba6050c9848041013a482407d82631c9e607e17d811a84c7187c3078263031a118ca1a5309842638440f187cf0f664d246fd8d33261260161ce8e4eb007461cbe8c1851cfd4d26029821d03c6462c2cf80452a3207649ff82eb048634cca32956f027a36ac2dc8d92a61309346d447b39cf60ac60748dd284270b2473d8213244a0ac407580df1c4e0a546a942c987ee0b22158c2b1063e364c09e97dd0076470c3d895688563084c9128277300a1ecc3d887f90f360ac471382950196354a158c213244a09dc2cd859f0406082c6fd8e8303b217a4121866d0561078e3d6980503c51f666c9859b0b3a0fdc16496c91d060ff473c83f5060b138c45a42c98b360c3494941e78b3619b433885e91d05078e70887d93006079c1648e8304020c140f181b11bf60cf4a8c43059cde3a1413d83a31c4d0b2630b8e850c3e166c8d1830d081612320f3c1e70286374a0f3ce6f0fb200ec2cf930905923a0cb7b980103ce) (ReplayFast.packedGroup 6 0x19e31a94fa80c7005c6c3801700c64e9c6f64063819e018c0bd80170d9e061c366861f0312150c3618dc301ba352407d812100ce183c35d87451bc218841368dbd169e5222033d55906360cb2031c0cf002e018c033801301a206040c18d611bc203f426b811d0f3e20dc06b8dc301ba03ac6a48dd708ee11ec6ea95a31bc9035e00b8dcd1ac2033c00983b90d9e167c35d93ff023e36f418c82631a91034606880cf0082005c03180d700260ee436686cf0b3e044c07d8d611a9203f406f80dd1bae370c20993ff1c4e14246de954b1b820d8c0c68dcd05f6046ca29957e86c7005c6b080131bc20abe26b945884c70bec06f8b911bae389caa5411f8b3e033c9ff801700c64d2407dc0410b3e16746a940cf819e034600b8ddc819f033c06880e5002e375a068c0cf01c6036400b8d491b8611ec23b80171c4e39e4b898de91baa014c6c3841301ae004c1dc86c30d9a166c6f2850f09d232d44f291c511b2085cbe0815101e1033e00b8d20814b45cc920409d8f5604aa00bc0670026038406d8d4f013a34dc68c8e271cf2351469384771a6a0ebc2da80171a3a029468f8105019e0f7c24a9534819f11dc69a84e908f63502052c01308ee34d41d780a508f6346c6a084e9011f56e445a401781c202746a78d371c4e351406d8d191cf2349c23b8d350b6a023c02985b9002d023e009859b008a023c5094017813a03846a780db1a3239e46938d371c4e351423b8d350b6a1884367859b1a3e005c6978363003a0d24698408f8b46349200bc017008617b404e80e11a9e036c68c8e791a4e34dc7138d4508ee34d42da8013235634942d186c30c2e1884367859b1a620d9400e81a101a21d7c0678b4c802f038404e8d1f1a9e036c68c8e791a4e34dc7138d4508ee34d42da80530026166c0c791ab1a4a168c00b8a13026a482200bc09d01c2353c06d8d191cf2349c69281b1002634dc7138d451a3603fc23b8d35075e017401f808f002e20bcac8409d9a9e03a403180d700260ee42cd859f00824ffc1578bbb04c637fc029809d1cf239549048e1501f60f342d18e990f9a20fc08f85ed106235d43d382fb1012561c0d08e3d28fe554241fc59f27fe37fc00983b90c3e183ca898d751b52090cbf680c2823f03a41578d4f0026167c9ff8dff079a168c74c821f1776014c020809d2412035c36686cf0226047c0c4808d082e54b23e6c0e9055e004c2cf8d4f27fe37fc5dd80530082027490480fb0772098c03187cd0fa61e9441894831b2d20c672a8041107d0f36074859f1a9e4ffc1578dff177639e470a80530082027490480fb00260ee41318e5500c61884367835d079a1f343e987a51062365c41fc5ed303e35d2418c06329050f360d8806501ae1aecabf81cf04860dbc1b480c326963042157c0db079a0abc6a7859f27fe352c02086170c3e125c418959901b60f346ac483181b6355441880771d0a068a418c0db1a9e389c6ae8d5901b6004c6a7806501ae14246a695910b6a20fc3ef94508a13015c41842af9a9e036c1e680d7055e101c23a80590a122d546ac450980821b0c366850910632364a8e43cd88ee183c6a78e2903021aec0c187450026014ca8986cd0c3e11ec29e8dd30082027490480fb1cf2389c2cf93ff01b6018c361859b0a1e38c441883cd1abe35f46b28d671ae6168c2da84e9196920c66c58d9c879b018c033801309ae04743cf87a5106e20c45168c7f1922154c1e64a2d80260ee46fe9591145938c66d08e051cfa36047338e8b09d20bec9f94e29813a014c020920908f604d40d34e27882a39ea3eec7dd0251362e093806300ce004c23d84771c4e3a2409583af2b6d353e07380e90d9a1b3c6a794d91c52014c04e80412412362c0938e311c5e060c984c189022538c60738d4f01d238a42c2847b1c61362e6c5847b1c62374c36786bb0d861b342a285851c5e116ca1a8d690ac938ee0fc820b041a081c71d8e1e9cfb357423d8ebc8563166c1584e4f87f6470a1eac3fd2385004e00996130026393c0098e7d0b3a557c1ea4d2b8b3e55549ff8e0e87ab34ac755820707aa07e41058e3b07463aba71dc6210c1e167c6f994df2a3134ae009950b07aa0ccca9f8d2b1a7a4c240098e7d2a423a3c074971d2a8238ec21a95252ace36ccadd95ab1b361e343c08d6f2b130cf48e35567802639f4a90971d2a7e34f41ea83331a56550471d843526123a3c074859f011605fc6b7877d231602d412181d91c0209340c28e5a9a5700ec01e80391a56346aaa0ce13063e3652a9fc0131cfa1674aaf553d81fe1e0a1eac0131cfa54f42ce83d508ba34f2a9ed3092532004c73e95212e3a3aaca9e8d791c8254fca858e86aa7f083498480e10072004c02894710f1a00e43be87a10b3e1674a9283d5011610d405888c9001a090c08d81d92d2954f698480e100724a640098e7d0b3a0f54a85843502fe36cc04980b10f1a54f4a388e86aa7b083472054418416080c1048e052ab2392244dc221113534ae69295591a5517b602a85ec9c1307ec7044e7d802639f4a2054d981ce03846945465827e366a709c051009e384a71dce3b00255106a969308a533051c7204d5783f248947074bbb81d2355a5dac59b176a4a64bd085d717754c269848012a8670bac8e353a7874654729a4cdbd01f6358436686cf1b0e044c0c094831b9a)))) (q (q (ReplayFast.packedGroup 6 0x25322f7c0d701de098c378836311a221d41abc6d70e150cde1ab8875044e1bc40e592c1066e5ecc0358c148a87035c03d807900fa01fc02e83631196455c937826306c627c42e488d110ea2704509969d247e27821b1c0ef05e218ec13186d70e5a0d9cae9811f1a690bc613180ef01ae01ec03c807d00fe0bc4479929b06c627241b3864f0c5a0174ae542f185e20decae982f181de0bc41b3836311de047c8bc42f181ae03bc13186d70de201ec03c807d00fe017417885430c9e18b49934543808201142a1822f25360adc2f789a68a8703bc06b82630de24ccc36b8041008e23c447b88ff084e1904233846b0932151cc0542f180fa01ec03c807f00ba035c07782630c72572c327865305e223fc65a88fc85e3035c329864f25365d24518426381de010402289cd0dc2098c480822f25360d8c15b81d306ce09bc3168649135a287c58d85cb2e9228d2131c07b00f201f403f805d01de18ec4e686e101ae098c39688d311964a1c8ab926f146a51bc0fa87050b925dec4a993cd143d098e1b3836f023e254a077c54304c60bc407788f1008601041c785630331150e13182f1008201144d88903045e192415b826e84c7098c4e88a5905e226c42a1898b06f6098c4e88a5905e226c42a195d31315150e196895b01ae01ec03c807d00fe089c1b482d300ba150c46e880f06b2055c06b807d00f601e403f805d0a86237c43a88dd0de21c645028a3928de17249324a058db65a0c9e28a0b09724d622a1c041008e4844b828a4a84c70e3c178854304c6252cae9897506d2287c03d807d00fe146c87187670be6286487085d11459150e06b8747071e28145aa8567023e2504b92854296ab35041c78a0516a9353608f894096ab035c03d804500fe146cb80811f1a9a253c3b3905c940b28140e5838f1a82035c03d8079008a01f403f805d2ba64d0c6a7898106d22d526a7c767243535360e580d700f6010403f851b2e02253c3b382bf1df209248534d41935a57944a981cb071e57944a98d4106d2261c9a586bf25fd350603d804500fe2d5628d904685e32d541788a049a6f51bc0fa87052e921724bbd88f3279a2512502c263128a03bc47996f112d60da44e081cb00fa01ec03c807f00ba010c0208045071e412c7b4945925423e7a178c07d00f601e403f805d01ae34dc1318a0501de5bc46a6888d10e2238c90882f1143216963b3838f24350bc603e807b00f201fc02e888d10da216c4379287097a1b6c06b86f10e32164c1e2863522fa4bd42d29373116217241788d409a9b0114023894913ee23dc4b883c503960da41c790449a9750bc4f04d41a8de2532502ca1f12a628148be81cb01de240269bc561008601041c7819896ab350403e807b00f201fc02e8d3701ae29644e884350a36155496c8a4b2536240c1248b550aca15e415f90a496ab15545aa91370d26428a6a0c07d00f601e403f805d13a210d4020851b0aaa3bdc77a85790ac934de4e8807b008a011c03f851b20a20f145124d35a2e21cb41b6893c9a6328942eb8a4a9a4f10742a9931a9a3f01349764d1d8082011c77f9115088244c268cc1cb30bd32d60fa80d52ed92eee3559254947b15ac9084a0f8b2647f24eec62d0e6120fe31c92fc90473fac17d90068bdf192413740d7aa22035c175833d1969035ea8880d70bde0e2c48445efaed2035ca8889d714ba26444b082d3071e299431d83670e3a1b6c022804700fa01fc515859303964aac41189dd147a17bca6686f3107e414a4eeca2b0c760d9c52e86db00fa01fca3785c90be62c6cb8689b690475efc44396bb1479035e06b807d00f601e403f97692a2201744c889d7023e25845dd89dd0a8e0d8c484882325aa158451589b727be283a411c22712c20b4c532939d1196466c1ac81571045277602180410331035e06b89dd1047010c020818e81af0d9c03e807b00f201fcbb4951100ba275c52e86db132209dc021839f01ae32d41c78a651a32234c46a87e70ef21da4ade82272f6218ec28d85570b1a163c1cd88230f7a06bc68dc143028e3dda68cd171271656f45294cb592c20b64baa40d785a2035a4eed51113ae01ec03f851b2ed2264402180471776346c1cf83a1030a42dc68c89dd1969346e0218041008a047c8238eeb1efe0d8c4b0890905ee092485883a3211534660218041008a3dcc7c48f6d1d9e09242ab8909071a299265ac961008a0bdc1c790590aae29925ddc367023e0d8c4b0836912112d56020804716a9016e06a805a96ab1554b4891088f231e44412839a969b1bcc2e89264945b17242eb89f1a8de284a4eec2d9231d20fe26a878690631b5ca764809ae0a26da3e6c63b2e8d1e5e04880d90f2e51322dcc6e525c9150e4b0856b1291017602e81392ed514262b6890887eb4f341b4929680bb017404685672cf614242a183f50ada15ac4ee43f58ace01740468509003e0fd44bd4543803e0fd42b389f10ad225ec50745098ace1256a378665228a07d4b1380d52496580414d43cd8e0e018416c925a86cb0f1465f4363856e59f2196c2d9067a463a131c395023d03be1cb80ee823f018416c973081df08bc323957281af0b4cbaa405f80ae014c312861b0545017602c805700a6159c02dc66b2be60a8a005c0ef2e85002602d800b0012001c002805d05f6017ca3040d184fa0ab2067c2f71f01) (q (ReplayFast.packedGroup 6 0x50c8df87bd0f5655a47d1831f206a0a140cd8f1691d3010c02080451ee2093476848e78086011417982f51ee122ae021804520860bec7be480d85560d9c284983724d25e0c35f8547101a24f41b380370cae43240ab942f29ca251c4548948901b0aac284876701ae00dc02080450732591a284c2ab06ce006c284811f12b5142600d82ab06ce035c1b4892513150aae01b801b065a0aac4ad8a590de20d8c26ac2d3287d0aae03d807f0ece0e3c28d90e281af010402280d7115a2404378801b11f2164c28488ef01ae00dc26a983711d618fc32b87190ece5e0c2a3874911ee22ac40682aa9157237c47988f7097a4d52284c0d7003600dc26a98370732142447c88eb1202164c36c82d30de25c5c46e97bd11e6593c47b450981ae142226ac041008a22b448140d78036035c4818a590036010402283951156262a1cac6f106ce00dc00d943f05a60e444ad40d7872e0e541b3803711d60df447782d3287e1bc44804037806e017400d89350712047c01bc01b00ba24d401b892d01ae0d9c3b384d5123d142602080451159135602e892900f6011c03f92d51236146c176c3c5221d035e02e8037125a006c49a8929008e035c48f876721a20f1496a891a81af017400d838f126900de02e891f00ba243c02e801b126a24a4315864f0cda1b9c0218041008a01f403f80d711d20e3413582a5126217cc01b86f10bae532c067c2f3019d035e02e8929039600de02e89290c5619b437385930e32010c022804700fa01fc49885f30de2175ca5185a71ede414c44084d505d9006e02e801b01ae00dc362850911d227c4487917111a64a1c494805d279a175c4984509806e27c401b801b0a1223d4b1188e7124227dc8d78d4a91cf142400d862d0c9e0a9c06b8967006e239c2a397cd11a6221433b84990082011c48a48f5803618b43278509054e035c4b3803711ce151cbe688d3110a19dc24c8041008e23d44a48915884e119c30a920491eb251401b91af285e251a473c62d0082011c2328a43093219dc452877727160d9c9e945098036035c01b89670a1223743bb97cd2716151c1b38a4327a5142600d80d7006e1b143a388e711ea14245eb48e7a85e00da155d42f11e900de4b3801b0c5a00dc155832d11ce269c47748e78036035c4b3864f071619243168041008a011c135967f054a11ac233854709325774be6433786d610ea155c05d05560cb448742ab80ba006c48a95cd11a6221406b803711d21924316864f0082011402382a9054a19dc24c8467071659fa154c38b2cf900de4b3801b0c5a017401b896d11ce247c48a836d044e503c46988d1250e1f9c3ff832d121e0b4c4b882a9055624a419b81cb279a176417e928f060125c602e92c1125125b64b3801b24e60cb449e962312e9259e37086df13812496021804102d2063a490c9452c462702362c041008a08cc1bc950289830e2c167443b8732130206bc01b0c5a017491b80d71236259c1cc84c12c3e0d9c6a640d78036035c91b843b18320174362892102720174bc4815702d6473449246c5865a006c316864f093a48dc21d973b11a6221433b82a70dc20a9402080450d8a23bc47fc38b04d51b1600d862d008201141cc84c1134e0d9c135443b803618b402e891f12d60e64260961f06ce047c4a240d791ba1ddca3e899701ae270200fc559093a44b200dc6c50036017448f88ff003623cc47f8971003625b44e0801b003e0dbc4a2401f844a195c00f801b0e324aa43bd88d3250e26b421d8cbf128926b695488d30fce007c11286570e321dec20e863904aa072c0b98948934f45e4957496d803625b24b8c01b11fe27c44b6c05d123e23cc4e0918712d52506378870e91ff0104022838b115923c637c856d264d007e00d801f0d8b006c4e444c1845253221bbc36d0981007e02080472e0a265a00dc01f0035098e1bd93d2803f0cb402e8263003e1bc449889532e1a26b4b9d88cb2336269c4c3886b1202271450f42638082011c46e880f0eee5cecb82832d00ba246c4a089a722e2259c43588f0803f007c1318377073201040239705246e259a131c05d0082011c131437780ba0104023971704c75c1448d401f803e5c5c131401f803e098eb9d88cb248a23442ad805d04c6249499991af2cd6159c49081572311098e196805d121e24c438c807b00fe146cb9e8921097615b42bc8ea526a9007e32b83990e96159c91b856b12e205ac0d381390ada25b200dc3771196466c469928700ba24b4196894f134e260443588ff0c760dbc50c93cd1302017449686570e4e006c00f81d32f421bb4ae58a310d8a166c382942f04c5269e1cc93c886ef5cec4d381d30de21b841bb88ff140a417c4ff437780ba24b4022927322e226041bb894e940b011cb1e49fb870259f24f8c061253d27962a886e10c724bc444649e1a4aa27468f497cc938b0f142ad82f093434a444b3494d82720c9a47ec4ff0a2517be1b481cb078a41122a1c4993029134e327867486c748dc4c542f1a73a49e465f426389a64f62077c04d1d05035e36f92de80bb03bc2a180d700f601e403e807f00ba0d8c46988cb250e455c9378d37138903be2a182f101ae03bc13186d70de201ec03c8041008e01f403f805d06c65a1499988d311964a1c8ab92110bde1724a378a3113f65c144d083c51492004c65f89e5079a) (ReplayFast.packedGroup 6 0x89c1fa495b8dc658424a9c42322cd25463729372925b0da4496491f8ada247a48dc13d1235253e07f9578852b0fe4ada400b852a002a004c24d0011252e2bc897a8997036cabe439385b20e4a1dbc4cb076d0f3e32083ce92930184a6d476180c25602376c06129350c4e03083128633018418c431580c20c5215dc0610dd907b615d81ed05350de616383792c6d035e3b080d6928f1b64b6749458de6485249ec71b275124e637b978c926b1b74b4649318db25342496c6e72a7524a6371960c924b1bc4b1a49218ad653c248fc5572689246e07e811a922b03a4727490f888214221edc13d01fa13a41ed954c86a71ddc40782d3292217ec1a94909a4224ad4a504903920615342a489d2920726fc2ab8a0c920315244ed48f98c1a184c24843c789ae03f409e83c681a307f498080d091ef051c38748f580ae014c02a832707460a6a479d84714d123be44694c123e523aea3e91e9183123a624597e691cf09ec0fe9476862f018418b48ab8036513c286488780362c2a3cdc145042646fa1edc79b1076031c00883da90d3086418594f5290120360a8970e9013021404185f0900f0c9c9e0832a8f1f1bc437b8cde8f071b5c3708c848d8b1b5c37192388c3b104c403450981c256aa270c6f529cd136e13f827d20d90f067918f1b04f63cca1cac64304e209ac30e81c12e7d0d8e24e832da5d615a443442ab8c620894153824e8473324c0e586e70c6e0bac12189d9068e0b4c113836904724f341fa8887253a22044458835028a08248cd87e911a20d64035825501fe517c3c187a507ee1e3cad5843507820f5c155838f2b06329a155d0452976433a11cc239192618dc1218ca7068e2764ac182a986d2089c16981cb0dce18dc46988d111964a1c3f387ff233632fc127806b2c220c041ac840104120514a9e42398b920da464981cb05d6090ca7995e30c7e19643b386970596077c15540bb828242f203fc649046a02ec137407d89c21a9426d407b84d609c40db81da80bb1b842a892f12ca9011e01c80e12b3d006e196801a808b3d5488182852109010e312846680830a9cb1740378dc65f3200dc01b2a220114529803712120d8c0234037806e0a9415440378036544411c8991008e0114529801b006e2994316836b00ba00dc00d8a650dc6010c02087330a8e01e61c5819880bb234c442803700362994316805d1272194403d807900fa01fc33a89510bae297211cc01b008a5444529803714ca18b402386e300ba24e4328823906c6242436289b725be1274aee4363806e006c532805d1272588c51542398036017449c82a5054e27ec4844197ae9e46a2023c01b12c25bd400d870112c1011600d80452c1228aa022d609032e011400d838b1212275c01b801b14ca010402389c51011065e00d8196808b006c0228197ac122582022d6090082011445680370036011c532890906de28ac0e590452e0a065a01bc239276e00da145d08d1dd2093481e42398ec600da08fc6e72769033e37a930e806f0e3c00d8a2b006e297436c876714a6175c315805d1272194403e807f0be6010c08f89610472242414582a5074619d445388350b4e033c85982fb1ef508e602e8079008a01f412182a703960b3c81d4037803600dcc2389b6806f006c11c896114ba28ac0228047086a0d8c52980371212072c0cb905486c710d403c807d00fe19b42eb85f3096e347211cc01b14ba28ac03c807d00fe60dcc2585f3096e294c4db85d71a39065e00d89b7078a275a06bc54f298d00de163828a8037006c06b80370cae065c11c8647071a59f4ab981d3143e0a94119862b130e0e641b18a350b96529c9154363803608e40cb832d12a60e3432395730466261c4e682d3006e0e6450f86e70b26035c0e9862b0c3a088cb3e82a50cae1c641b191ef11c2237c9cb88b10e0612ec4f54363803608e40cb8647071a55cc06b861d00fe1bbc37c931d07e627aa11cc197120200dc06b8239032e0a9c0e94239865a065c4a981971202035c0cb8a1f00f2017403e82cf008a072c11c903906d224944c34239871e006a0cbc1972e3e006a0cbc07d01ae01fc00d85f30de20cb401b8043008a065c11c82a5054e0a2c47c88ef11d61b642eb839909aa58d417982f51edd0a2e1c6967c832f1bc400d80d7006e010c0208a191302253c2c986d907320b4c26a971706ce237440791cb1392055cb2781970ac227fa11cc07d01ae01fc00d85f3065a00dc32b82390c8e0e34ab982230c3a0d8c4ba83992a1e238446f87ef10ea0a2c4e081e1169a284c38285c086c701f406b807f0be61bc401b865700861b6431585d72c6219d4a658399114e24f441a80cf0b4d08e606b803700ba01e403e82cf06c623e411c88ee86c701f406b807f0be600dc1b1897512960e64bbb4363808a175cb18903b0732072c49e401b8036035c525803700ba01e403e8363054a0b3c52c8a25003658c41cc886b13150d8e00d80d7149600dc1b182a70552240a1b1c01b01ae292c01b8a59072a228c8ab950f07320d8a1cac3950036035c52580370cae34c433a43958036035c525862f0c6226c4481967d0d8a0e544c542ab871e413206bc0d7008a011c15583670a1220341b48767115623a44ba82fb12d64b544d048ab81ae0aac40683670a1200dc02080450ece239c45590c92c8e23a417d8ee31fee))) (q (ReplayFast.packedGroup 6 0x331610d8221062d32d647c869a992f18bc24e982e982b18e4a5b92ea83e3327431289b703e257a25faca7f06da2dba4e8c9d1183128deb5c8a36941f0b4c5074be78ada15ac658423783ea08da5ebc56919d92d76a158bb70dd2323a0aec09302b91fc612380dd040609fc15691a10fe12d660708d32843b087410c826a963703fcb5248e791ce564a21cc62f110a10e444b4b0b81ca56aa509c6f10ad61d2a1a9c36b06a504ce2648571026527be074870f0e1623dc9a949538c0217f4bcb4845835a15ac99547dd835a15acb9347538ad606b43a7924310e24f821c1c20d24f5032616c8312801b07f4a3b87990192003400787dc846f198cb0383ef01aa0a8c11d823713fe00d409a93e286fb0e649f841ad8ad6238c64581ad27ce074a0d6c1ad0ad6238c9f383830a1e34241be875324850e0e2b588e327ce23542a68844835b1d9c31f81ad0ad6238c28788150e860d9ca0e93170ad6238c40a93e7035a490c3a786f90c7e1d0c1b3941d0706254a0d6c37d035a15ac47193e70a1e31e464b92430cae48fc59748458e9e1be4287874f24861a842fa86570e5617aa1bec56b11c64f920d6c9ef0ad6238c28793e711aa0df43a786f92486195c2f58767035a158c90d88448bd717ac68449ef91c615ac9f38c8b03a50df64bc85f5291506b646a8367286e06b40ab856b11c64f9c2878815283a1d3c92186f906fa254c00e437d8ad64f9c1b08a1306fa405a24acc0f16ee4f3454b41ad8ad606b424a837b13dd284e1c1875293df238c9f3850f003a1d3c92186f912a7254c32b8b0e892b06b42b588e327ce27bc24a48458cae21124f7c56b27ce1d3c92186f90cae48dc5878953a47e2fe2422cb21261a2d423a9c6570bd7333491f8b64892b06b42b588e3278e15ac24a850f8ca61d4a24ac01d2ba62d620d6c56b11c620549e581ac88df45140fa82bf24a611dc14d41ad8ad6238c92141a5883a291c2a994ee80ff159c2f5856b0ad2159c24a807f198a28fc383923702720074114913b1782527c67a81ad067e0d040468d0b07ce53542878417081e104c25c8c9b0a920694686838d16ae5b8463184230c8a158c231438d8cba18fc3b38694835b04e43838a3f23d61b4428783ed035906961b582d3286e232c8cd81a506b1083e10796b6843f18fc3b3869a834b055c0d3407f8e0a12542b585690ace198c5718a1307d20fbc0d28ccb0ca201fc622849d0c5e087c561886b17fa08a41c68cd108de1704bbd85c9174a19cc8fc949088df1c1433196b90bce07cc0f7808d019a06ac0d4813502ce00d21c6c5690ad62b0c4358bfd0e0a198cb5c856707de179c1f482c5188a18bc24e841d0a9627bc4f9851d071a333c2378845114a19cc2eb916a908b10742a5871b243221148ad97f70d5e165c2cc8531012639bc0ac878888df1c6c33b88a52432456c3578e251c420d24298421f8ace2b8c3288225054e18bc24e841d0ad21c6c28e8677114a456c2c9916a80ff12542b3856b15c615a40d28ccb14260fbc1f4866312a61c14b5c85e7011a0cfc0f785c12ef60ca42e4821f04362e944ff82e100fe32f45fe8ac307eb0a9c1fa41a594260fbc1f487050cc65ae423781a52576254c0698b0b011906962378a1307de0fa438286632d720694240808d0bcf04bcc3781ad835a27fa240c4b12a61028605080c288df07bc2f39714837f08d405b81672579069650987050cc65ae424081bf251607cc4db813502ca06920dfc7050cc65ae450983ef085e27fc240846f0c4a184c5718c450a960fa42e485bd197a465444e869b06621d9c09a8cd1136e06fcc2f4a1395c61c1433196b92d8a581c9d88215163617946678cbd0db232cc622854b083a2f5c21589ff16ba590cc378a1296bb311431a85c916b92f5e6598c450c6a1b642e4848d16bb1264a5f83c518f92c6eb6286632c0e085458d8423240e123258dcae318fa2b8c622854b2d8a172425e8b1a96ab105425b4b1b8b7232f2571c7050cc65ae458d44958ad615a42b38ae30e0a198cb5c8495167e2c6e91483f3027207cc9d884cd0a1d2c2e4ff986e95c72d74c358cc48bd7199c2f54a65a2d2124252ec2a72ccd296638d985a94970304b3f933e946b1b8c52549978c6628d44cb4a5381e60b3a35cc85b0d71292e01e803b06d65ea2521c03d007e1b9c2d44a3986024a8c12a4a35a4f200f401f86df0b5128c6082815c945b039c6994a2b9b520bec3e987a51235006e00d8e848bdb006c2f640f1803603c2512c01b2a6d287e00d95149433006c571452f803614ba1adc01b06b51a7e00d869e9427006cc2c4a0b80364eb2502c01b2f8910ce00d843293ff006ca2749fb80364b2a4fbc01b2d5927c600d9664938f006c4e342df80360b7a46cc01b11b105d600d817493d7006c8cf49d7803652624e6c01b2301133600d84cc857b006c15e49c980364b1a4e2c01b2599270600d92c8858b006c162489d803622724dbc01b245d26c600d9208917f006c45f49ad803646b24d3c01b234900d600d8034811b006c04649a19dda092482649978dbe47524c8c25f067a541239bc01b08261cda4c5c08b2b35261e31b97d881af1b9406b44a18c5e128248ac0511229260638d933a92f75bac009497586d650f23bdc7170ef525c636b91d092db15ac5f3496b8ad62fd24b3c6e32fa525862a5836287eb) (q (ReplayFast.packedGroup 6 0x391a72bc59f0da52bd618d8af49c8f0814106903a9c7f015c108808c9047208c17a82f71fd937be7b18f6105e63d7a6f5c58721492aee55d91389bcf017cafb4de3828a050c09e8f9687970ffc1e540198032030a6ecc1d506860c426e7cdcf22620ff488b4dcf88060fec8914dc99b9203840748ee69b933b5c0728ffe82ef26dc0bb4dbf9b7e372407280df1d89372676d80d91e1d36fe07080e901b63b1a6dcc147027e3d626d7c05301da02326d2d4191e1a3c7a6cfd6f9214519ee33d903c82231034088467baafe41a233cc67b0bea19e26ccc5892141362631686d72ec1044607a811094d7604425b46658cca5ae20d2ca7514d629c436b81a4921f050c4874d7f81ba3c3a2f8c5f10cc202326bbc3fb2239101602c84050119358e89885892281350e8948589226902d612480b491cf04fc4734d3980963c12569c24915a5348eb8d87bc961715f428c490f827a3e62063d745018d23f609f8f5a8223006408847af8b3e1b3c0ec831687ab01441ea478ba3160014057448d81ea12da17cc64130c90276391871f091a027417c878b0b0e3a547488d77031205fc20481510aca144c69c8daf086a138c27f85091b321e3408287af2a691e2e17c848d1afe3aa4204956c85f3027424682f90f16553c754478b8b0e553c74842f9813a0be472385871c7d0be604e82f911fa161c74a890f031a06143c5490f822a1c8c39086cb1cae0c5417a8d8a8f17161c69c80e10e463a5438f8daf0f164d04ad5478b82861e2a47ec2f90a223aa217cc09d0286123427188fd1d2e03a42c48ea91d6e13fc6cf80fd05f2398c17a95a485f303f40a1818d030a350c6dc809302561eec8d187ad05f2462c3d0890f161649d408e48fd89c61c8c38f85871d2a3a4427f8d991d0a468c3d682f52316395c0c681851a7236bc2b280e104e902762468def0e461c843658dd91bce377c2c18de311fa027407280eb1a4637140c18189031a0e8c6d28d631b9e0c546e4894f05ea1e7c3d58d8b09c613fc45a8d889b17365c6c548fd881204ec6df88fd1b1136fe09e956d1ac50276204809d1efe362204ecf81081237646df809d080658146f5409d809a3b046b1818902fe144c6918da509c6497c082809c9d83013401d8775060b1eac18285129b7f3e040a981511b92358c39086190c221c7c3b48ec10d324fd417582f705ea36fc6e7838b29753b061d08ec11b9d3e0620487210e3e146c0a98dc9041208346e291851bd53dfe27f8f7b829a146274ac5870b0a3a527bbc05124c53b0617a8f6e9d3b0d2400e4def9d3a37bc2c38ec09ee7183c30f8466891b1864311848c9ee3097cb3b4af590422bd410581fd20d52bd641090630402421a410c1ff041a082483347a796da2e941cc8af486e35acc1a487a710420dc27b7c13d19ba55a24fdc2e113f53db64de88a9137d211625e92028e0712f4422450b8e06142a4d0c56b275e284a006c27d00190a2e14592cf1341359e1148d669ed3254cb914f3391ee498a78dcf1b27ed3c8e079938c9e370fa40f9808d0b8208841944eff80c2166c38294b286ef089c1bb4eeb8c76538a771c71b093a107433b88a52432606c8ad40f180a603c212dc25b036e075a770c6190c461242768c03b2ac13b3e02682a1018e00043ba479380b2102c95940b387f20ebc05983dd105e1e4a742c0fd2a693a0e38b974a9cfb021cbe34c9d983215b48c8494b8cd6619a1dac42d129650241da8c9c9cf7404c2228eda9cdf3c3c7fc827d1ffd3956307873c957339542b5856d1571395656785691585393e44294b09c7b2ff42b48c089c63108c33184909c53015402b83269c4b21dc2c64e1580ae08540464dff8272201a6fec4c3097a2aaa6f2c6130c1a014c02c84969b2f15ac2b68b9a9b172ec42b48ba495b31b943748bb895af1b942d34ad5849a2b4e2d188fa95a3021404582ce958b3f447ef86711fd108e65cc8ab704722fba55dc58722552abe01f803d00723b82551c5cb2da92a4e099801c950300cc1204a73878a222442f807c8a1f237c287434b869622c2394c5f90d4a1ca429548fb9b2e2b5c6c5923715262a046cb8ad315b223ecbb18ac50ad62a8c46e875324de0e64568823714e52a8e56b8893155d2a066cb8ad715aa2a0491b8a9295031b5c5698ad90de2151c5408abb261615b456293390abe162c55184990c724eacb55839914e52a065698ad90de244ec54082d306d650fcc358a729ba70e644944d97871e2b4c56c8d97154657949a5856315022abc35b86bd0d7e1b5456a8dd30cd22b126e9c6f10ad612f42a48c672406215c19984dd0652407caeb4d9795aa2abc5698ad90aaa365c562856122e62aec288856d0af244ca6cbc5550db62b4c56c86f10e3215ac4be84bd0ca6195c4a98c6715a229cc16888bb23790b7616e81d895a7365c9db87650ec62b5c56a86d71ba64ecc4688875069e2b4cb4791490b922b44b7486fd07b2509cb968ac49ba74edc3b18d8b15ad365ead48aba9b17155c55745c78c1a171a6bec6db0e1d35d636c883510ea169c38681c106660c4a3a6c74d25ad35ce1538b669acf194490f4d5f81560a948a94d53897a354a425c84b088d354e1e292e327d9353631b97809a975e84a5294969a8359b44704d378aaa4b6269ac6e905a6508a698c38b031d347604493709a133b7c80d84412045) (ReplayFast.packedGroup 6 0x1bc44634d0f8c7e343a829d053190a152c61950538a921554626505180260ee40608f609e7f15ac2a48f3e9ed352bc8b693e69e7f12f47b44f379e6e10041fc8f3e8d0f1a1c3134a8195022c642a68b22a08b18ec822504b882e104c34c5045844e113a820c42b286a40ee32e84969ef306bc89f81471ef140de20b84130d3940c6009840107f23a2a472c561143d0d461a888e4a05f014c02c848ea04707cc01a4731a242523484147298e621ca43974fcd8e321bdc988926e9f7b12c40464cd398920f146694fa18c825c82240c4810c26444a1f6c3ed08553e7689f83ff18e93e4e63388768d4f45b41be42a991a60aa43534f87983e0e645b04f5d8a92339a7a9c54d19053b5600983b9252637a474c8d452b763682746ce8d1429058e76a838b0cda058c06a8f529dab3b5481b4f539cfa2b4428d4efda05e3bf48118585225d3bf62c1858920613b7e31692469dab3b54aa3866d02c615fc1c587391cf93b5676a8edf0cda058c209947b09f606041d0843503363bec77e858520253b7e0c28ed58272058c1ce838b0cda3b54c0c8e7c9dab104c07b8ecd9c7e0c9a60bc3090ac92b16888827b04fe3c72047c3fb011d058e0b181852082058c0c68163158a458c1c78564958b2b14b028153082e3b34ab68c169d9b5ee45624c17886a1c542718c17200a3b7c0718f52982f3b347d38ee91fa2038460b4ecd81ce3b5476681ae9dab039c7ae8f931daa3e1cad54ecd8f7a1eac45a812b1f7a04147664f67a2c615921efc83707bd3d4e7b38edf1f9a40ec7ce4dcfa03e0e4418d4ac5958a15fc20981630a3605340c281a6958b058c0c68ac52a0e058c82084fb03163d4c6e78fa0958b058c0c6904102c606146e48ac4a08319b40b1873b2b521da27c3d18b1eef1efc9064dcf9b9e3e1c0a1803b1b9241047bb90438b0e4282820c58722613dde10586711eee445a7dec7bd0f7e1eac8c5945702552b167d084e3158a3ef460bc13f020a305a81fd18b0a1140ee45a91752b553ea608295349d770a9c54d46238c463e3c75d4fa393fe0caa7c7ca1f248139fe36b91fa816b038c05a47038a921c0a240c65d090129763188a5c853307eca2840a7814e0a626ecce7f1b2532ce1c28dd891fb050c47e442b8cba32ca1dbc42b076d15ee31a857a81a3013c06848618db62182723c71b23b528161c58a049ac7431c7c78fe716364182365c6cb0655058e72381531ac605f40b18187073e0e3cb02851b0826103c2328fa89ac7391c0a9903b2c0a146caa783f708263e1c7d0803b02863e8c2c48d991ac6445c073820b1eed40ee1cf8e469e733ce4598854d165140e607380e9213d3dfe1c391c69cab01447bf46238d76395230cc6190c46125a819c6d7271529ae3228a6a9c8f391c1d542ad81ba032c92b82ac9c8f56a4336903295eb2bd47235037a4ee40d62bf848ea0670e3c3b4501b959e152455b4f398a92155c5a44f379e720ff479b501781fa562a809cf132b4e3b7a803cbe719dd3d4e897914321593bf67a995a71df93bee77d8f509daf19ac76b4ff9a94a169a7fbd03f2172430c86285a31ef90a6614c91b49efb45ac2b6938e98a7314c7be4e7ba3de47842694443888639ea7f6c9ff2dad3c9607380db1e493eb60a3813f1f5929967188a6483bf085c0ef4feb8dba5a3a7f4c03b25593f7ea47867685bb18ac31888fa83bf0b740ef4a65884651d453284649efb557462b403180620f4a76cc143028e3df2221c443087a3b62289c1530a253f2606d80e11d952a062ac854b1691115622a8a8107a53f1e21195f69f5f04fc0a38fae9f7b3f247d386711f79369605f81949aff36946bf4fa98aca3ea277dd5a71df53ee64d9854b14193e462a58acc9f0f3dd47c886711f0d3ede10492629f5349047d1d12d215619c48a04f5ba68e42ba26dc091018d0f0626d83c11eb6423a7d0d033200930562a68c149f3f10b42118564801b0504006409f813e030a021c61500853e5e29b85649f033d8c0c48f729eff01347dc4f638c1e187c2314f618c1e187c23542dd862a0b741884f5b850a4192089c6cf0d9a044a7acc231117d3a5616f83149a73013469c4e479c8e3a5481b8207210d136e26d83c09cff548c73f4f57884658ea78fc60f0c4209ca787c25904ca189a6f1c60f0c4209c26eac61326f936e630697648fb31b7445787d898a7175c2e88c528e2b36e46f140b380265c4c6a48dd71baa02cc69047138e261a8438a4f0d844e5522782c5930b2a33d2773c1b703b93b6e31586d929ae539a76bc29f0c4a1242763cae906d62a5a762c03b1d6f050c93147f185f61fc2051d13f2382028a72bd6e52cde33ca19dc147067538ce1c583a48373076c0dc8e569617104c585431d863a1b4c3108eb69b9337247194d3980a234e26f1cde31eae05047b04add8bae2b72723ce951c8d341e336859b0bd2341a6e4c0e71b9138ce6e480eb01c63b6a711d54b2ad623ea694c01304d634a47118e3315aa37ca204c40925a53b0621184909d6f0a7c9124ea99f6e3f1c2d18fa09d2f04fc0a38fa89bdf025c0634113822626c2411c18102f6208a6d2c0e71b4935fe6bf8da49047208c6f74c17982e54d26dcc1431b7104b609f812d035d35fe0758d7e9d2b082c101820915ea4102742d1bf23ee4982731ce63212a0fe484c4e6388020ff48494e4795ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc67881ae855b426488d90832f0635fc0d181650d4a1e5c15694e91a86082c788902104fe032c33892f70f390ab67888ff304fe080c12382ac8f2f35fc88d858911fa3d0c0bd827f22421e5c88e46a59afe426488d90830e3e23e419787450d6e1af418188fd0fe253dc18d82430d4a3c447fd81fd05591fc67b28f110fe23fca4d0cf651f323fcc17d93f491fb162447e81af13423d0a487c90f0326367c0a4c149021244c41d24d9f88f6068a540c147027e3eaa487c19d08f211c423a80a7121e05941d2814f226129965648acb2e022b3a487c3a52f06066444dc0f5017e1fe6254908e8b7f3d7c7f78ff11f2a243c80b40bf81ea1c7c04f848d16aa10a4323808b0d6e1afc31385bf20320cc2053c0a70d0e160c05f83a3212502fe05386870b0602fc0ca80f5074a226c84747c59b3e025c7f040a78f8a029c0d080bf032606540a487f914ca3e6c7518a810ed1367e06d80c7028e42f2691c0c9238d2a0607986811a460b1c8354a65832643240a4847513d6424cb6283a3063e1cc487e90e31d3a3f9a3fcc0bf2ec6029c0c987c5032a03cc0a481a10ff23e6c9208d230ed11fe6ac490928f8b5d8c05380bf074a052c1d481a1032a0c7c3b4829b0cda299488d8d7f0f8a2a041e08f4901961e743ca87f90f7a0acc03481fd035e3ff2540c6a515011f166d287c494cb03d4257908e814f02fc05381a6913712bc3b446cb807e498a053c0bf032a068cc0e847b0916120c7cd889b0746029a076c0e91a65029e06980ed21920c9c10886c11e1e59dc16780a72bcd1b0636086ca91375d8c05f81a308f6226c88d90251f7e28b47f0489b83260e940a78f9b032a03b492087690f8b0be444d8fa08d4b446c6cf85891e2209f47fd44658d160b1c83342a3895e12c48db41b597e238f207cd5a71e9502fe05f868701f2160c2558768834b161488940bf81f2067c0d280bf086a51a43b48efa817f067c0ce817b017e06d47cd87690846197432084912366427c1d181551a4506d62558769226d0696bb1819f01f206d415181a508ca542c53241a5a8d2066425684a9034a1da4be483a687cb3b2476980db05425d02151c423033e06740b381690ace05ec05f86a51f36420ca4487c5074605546918ecd15a23f1c33583d923660fa41f28615039a3a54151927103c216ea691c4230cba0be4165840509211f168418f9b22360e94123876905f23e8444d834529ee3fcc3c9c58920ad1a960bd819d08ea12aca8d8769086a3f0c88f8f8d078e443a0d2c4ab212903e60b480f9036a160c86781a51dea419434397630592092c35286930ed11a961d290a9067a2f9a164cab922650696bb1924081f306d40ab976302d206740cf8f911f36348c07c83a3248202ee05d902481f336fc0cc90831f360e9407c82c922421da419e927122364264336865d034a1e4cad78d4304160ad4a7b88fb0ff23fd475487c5050304fc0d741a59dae124420d81a505021a945388a77274229ba164d1210591348ebb181b51f2242640cf819d02ce05ecb3b911b1afe49048128f4911fa06bc4d0c27f1a45069614081a514ed0a061cc82811522268454b4f919f2249048a99093a9fe450a83bc13f1f7d3e461d490770ed10b26c078f91059141de84983a4836b06d483b9126817702ec6df81af0f7a1e5488e92611e9141de0da90f120ee03dc0608199095244e48a1453f8a7e4ee28bacedd2b4e3c428b5c0e101b63b228b3d2fb203941de0609077074943c60da90f12ec649048a19153874644da8a1c769074d43c60da90958ed20ea20dad763058e43c42c1911b02ca06740cf865d2dfe42641d290951afe57d49209143036a1244205908e836b51b40da89b6a28740947df88e720f543c684994fea0ef066408590f097cf2f9c83b8d8b06d638f27dec4af1f7945061cc91ca843b0b1c32188ad04e2087411881daa27305ec10e91b6a0ef2fc45f3836b1b1539be37090b69b3f39bc6cf907704fa3d0a898c33d024944be0429850a24f1da47cd4a95952a0dbc5ba512380c252ca890d11d0496446a88ecef11dba162477a511b9b3e400288bd15304d651ac11897ae9a87350c81451158d6e573a6a5c64d1a95444e7c591331f82442c1e3911aa0ff41fc07380db1e4141fe80080dd1e2141c6838840120fd444606d80c6a1ef0a9c59950f1833252041354a29945260cc65350cf81ea027a863c1411f31431668e8fad024a12340cc50c395a251ea85cd00905e63fca78acf1505e63ca250dca1b048206f418950b78de2602a859c36b09a9427e84783a496d70db41b78b6aa13343dc8788589201d41ae166906a99e7326463093ed19e51a4634686910759425605e80f8a12712bc258908f86820cfc046506d8dae4f5a386c6f129261c322c1c58320d9283e38e8a0e9153193c4545087893a155464e5083a10e4372832d06521b93eb60428089024a27227cdd083226d1a1e343913681773eb405d8f9aa0db409489985872249160e2c1906ca0cb419486f44b5896a12cc046508b836e38e2843d00b0b12435a842c2310069420e9bb902aa0db41b481346878d0e44e22c1c5850b064082836c589224d37be06d8deea0d71a24050506781ea0282803c6df264d2f9e5f3900719a141962c2900aa00f15a480346878b0a40aa33fc67f0d0d418e3219232a0ab184c30d869a918f) (ReplayFast.packedGroup 6 0x12a63178a5888871794221448d8de21be45fc448b8dc21b5c5f542378e0a08da02dc64d0ba25ad42db81e107b2016a11bc665046d12168f493ee89070b4c3ec447fae0a45a4215447d8dc620fa238d65f066110ce2eb93cc82f305e4a7e843288cb1b9403341f1846e07c2231c6590e0a1794afa84072b9107b615f80d52f1e07b48ca8fbc88ab4aa4396863b11f5114e2e88d8888a31b5c9c588d110ea1744385444f8dc63a0a221c3e92d890fde0d1847b034d0f96164846287af0e6435388b686230df48b69140801b037400642ef8cba40bc1648cc70d3d0b26309861b0d290ab66729820852738a47d1421380764db44a741df9f92036478941db80260ee47b941cf839e155c7ae41cf9ea6327a0afcbcf0ab22fb2003cabb20550016002800702bd025e04980971d9506de04b87b2834b184c30d869882c318fc3a141558956547a0a5c4111c29052616c8314821b36e4afa410b9ee2097c015960282131a0c23240f98e4610b47ac906281e703cc78780a081a303a4073909c818f03840748ef08003000451280c700260ee435d860f0e8a396c00d819301a248744d885ed02422f9c75380130772367c7b140d1a4823a82063ca1f000102fe36c85d70c9e4844a1888e106662214a5583a481774e1c19e93030749029e19e977f019102661d28689074d003e37182d3089d0006bb180a70002003c04c81950b065e0c0c991331efa02eca8d910901ea0304a358d1d091a2d54092808b226a00bc0ed85a320b102660078001014e5d8c0ca85832f06064c04c85851efa02eca8d901501ea0304a358d1d091a2d54092808b205200bc0ed97088133064c2c197830d0e02641d180bf017702ecc1e97a6817f064c21486470d6e1afc0aa832a8133064c2c19783214a026405d983d238e3f8c8138a2d1f8102ee22980f51a3a1234a1a80c3080e125c014860d065e049204cc1930c8e05540d3400f8002029cbb1800f0b064194bc181990216026477a80bf0176428c88b824b059102fe0cc810b0b0610341eb983d2696049435b86bf30dd02660cc810b0b064194bc180990176445c05f80c68177042c07b80d1024a60f4a35832f28f6430c30980ba81a302245358d1c818f3bdc8329783222e429412588fb203629942a48ab32e022ac205fc58515723b7412590008177101cc1a40998332042c2c19065081a0f5c1e9983d2696114401981250ec2053cbd780990b0a42e46c54099b07a066408581250c8a5e0c38f8ef7013204ec21a80f9052639f481382430a7d026677b8125029e4194bc190a50496445c47d8a6503b2152482d90bf00230bcc53d400f8002160c05397832a364194343976302f6003c1d1960101320c440088ff72266362c179905880231a1c1d1817b0b06546c38f801101761a1c1d1819b017d00462c28010817f3d2c81380db217e3e2c82d82131ef102ee2c1817b035611dc23e8473039e10d488981a50023208c6c5400f82f600042c180f501760e94007819b0002160c239847d08ee0044053400fa146160c0d5810d063e0cf484783f709523eb483f90251e923e2483d82430076003a05dc17b0002160c05397832a3603d4bb183a5017611dc23e8473033605ec2c197832a3602fc21a983d01820694a7b90270b7e3df46c581cb157102ee2c181ab021a052c18f8887067a0c84847959d07ee101c2548fad20a6090c05d8f65202a40a48b384d72af62d5a05dc5851e4a42947a5910b1f1641f401f800f82860342000c00f00023e6c1d180a70212031c7a480bb0f8a409205dcf9b02120e8c38f819d0176052423f8485036e073a084d7830e3e067c069848b01aa120c8a881951e1e2b44a1a84550c8a118a063c00f00023e6c1d180a72f061c7c08481a30326065407981550c1a184c0638d2282ab0cbc8e34109801e00047cd83a3014e1c7c0ce815508fe12140db95af039e36fc08485891d2e05847a141cf81e63c3c04f41b78c8a5e8a0aacf9b0746052647c91150e89042622191748133097c0ef4001801e03dc23d847908e2029cbc1871f018e00040d18193021205541d18d2280030674053871f2f06003c23884792c0211ec23a816502aa0e8c0008098818f085cbf28e39203e0b3c0db95e8813334e4788900b1f324074814900907fa0504106809901b23b740bd8f0f03be268204cc2a11d9e1dd43cc80032829000669c81491502026479690d321c242c406d80c707fa0834000926282ab5e0c96a97ff2c1e431204cc15502f62a041f280e115020f9401c81af02c21f047a68f3d01323ca20b0c4db07c9055669c80f70332055438a951b1e1e433c0ef84a91ed638fc04681f902c2036c7838f011e523c547b74161835e498c3de8f3720e21e5414280ca82933ecc79890fb21fa43b409f80db074606bc06390b50f82000404cc20d28e10046bc1889a801f029c487800f033a05240c9400fa236003c008819f090e064c1d28869204a40e472a91251f7e446482c813f07f600f410192628023446c6bf8f49213209fc06587950f7a409483b81ae801f446c8418727074a4264156819f090e064c8a888690d4a46e48108fcb1f3240747f980eb0692080c1238373103a206440f88290fa21edc3fb8a3102c20ad400780110132026c44185490a4619bc0e783dd05de1b9c49c8bee8d4b162407387931fba3eec1238349027e)) (q (ReplayFast.packedGroup 6 0x2d40db8de3016e36e20dbc6cf0b3e37640ee40b58036046c238860f0c2e02d482580eb00260ee40db970502e906dea918d9500c640c40c181b715762f9c6b58dcd1ac2368c1098dc6836f054c2bf85188237006c07583a5036e006c0f3876901d60e940a98b0b0236087e6b7818e8237006c08d86210c1e03ac136801b142e02e46cd41e781d60ea20dbcd551bc602dc0c18a170225046e209947881d702d400d80eb031a061436186170d9a1b3c364860f0d76046c34c847108f6271208dc7692b521442075c18d0d964e140dc40b58036105c9c2939a8037079c367859b0b3e1aec05a8d6900360c540ee956324d217a45da8eaa803702d46b48d1b1d5e004c01f86170c4203ac6aa801b08ea29acaa0847b1bba0a7c00b8d5724c5006e0f380b51ad23abc07585631a46377400d8d550c2e18842cd859f031e50d414f965f1aae555c09a40eb8c2e166c158821f0bd102d60f383a501d6079c00983b90c2e1884367860f0b36167c08d81831f2e35bc138843508f6355418c8d2915a65c1414f965f016a148c5da897b06de23ea08dc0eb1a36079c757818f023611d422d8a6b2a82361c0db8d552a32090c05b82eb1b22555409a8dcd1ac20dc46d141b78cda1884307826d286a22646ab81351b86368c6e881b71a9104d668d8013007e005c931411b9d5e183c30b80eb0d3203ee2c0876881d7346c75781e70d9e0ac46b780eb062a54acab18ddd0236396c70082471c5503ae19e81e7031e166c2f48eaf061a102caa082210cda0ac4310860f2a5609b4075943501f604d405c40eb81d6348c68d8013007e1b0c30b86cd0d921aec18e8b551ce2356413f92631b851dfe2cd85e90efe185c30786910d35079e00983b90b3e3abc0f3818d1afe34bc23a838b070e0e7c0ee8e2315ea35e46ca81a10095361e6c387689af329ac6b54d2f8e761b0c30b860f0d32305cb96876883cf3abc1588c170a3a14dc0c681e7073e377469e8d791c0234bc37582f72cb537ceaac83a31b492d565aa8e091be537c600d818e91371a5444d4dd78b3655146eb4d93a86a364a1b8c3711ba137666aa83149b83076c00983b90b365a846e08e6718a631526ebc59b2f2937162f681a1015136f67dc854d0ab226723e6c36d0f9936362208349151535de6bb8012816736340594299a06236fc55d82991b7937060098df90b46399a6dfcdbf041a08047054dbf9c9207fc70d40b9817236e60c181129b6f004c1dc859b2c163a326d6d5590312369678f80131cd63b0c6a38ad51c0d367e7358d8305f6381a05acd451b02381470d80b50496518c6d44d6b802600fc6b5459d848e092c69241758b3e16742b28175031d366ea1a8dd89b1b005c55d846683731b0c36686c90b3e1aecb1c81b89ad7498c3efc143028e35aa365c6210c1e09bc00983b90fbd119e3658012808f004c1dc861f0c1e119c6d98e01008e0d2412682052a722a2a3e9c04b1cf2384a023cd23008e471c6cd46eb802e363208dcd23002600fc00b8d791b66380407f811b0f4a1e843e986eb040a3902375c6eb0ef936366bc85e11b6534be00b8d79289236ca5a7cdbd2a962d3c47d4ce59e3e33940094ad3802634bc6fc8ad31ccd361e36186cd0d9e1aec2b285770a8935fe00b8dc301c634826bbc4d71af135be7cb818303b5305e00983b90c3e183c60b4d5b802655bcabb8dac9aab167ca1c40eb802e375c0758dc294d729ac0094be797ce59141018df49a8751946ee4d39a5323772025c05100963552691c01307fe3a3a68dcd6f1bb933c675a8e930b0e378260bc73b182d33966de8dcd1a422b546f442b98c2e183c15c4be7ac8a387a5aac20303fa37c258fc07700e212da55ec51100012a0619e80c88fbf582c71a88fa88e3185c30784708eff185c3078a810d2d0a666e08063002600fc6ca877f0fbe5c4c14c4abb9576371c0a08d86957704fc0a38d8c95035b2434d45018e0e448c28091ba8e2b1c546654821a0aa60823fcc7f91c5a082472147f99c5a36dc73981b71ab51a1633e8684882b17a489785f3134e105471847f59042398cac244fb84120acc3fa833888e313ec8258f7a865711c419544ad895a1fe2505d05905ee3e22015c02b004200a411a8a0a94ff5afc39e4a6b87f23a1a532c4031aed28c654090c7201128b6a859702936309acbea827093431bc4a61870e927b2f646348399163d243eaf682b291fb08041ea41bb8da213340dd850c916f1c1c7d1489baf56577c5da488795960a9c5a348839d762c4a147c657051d06ee0dd96da90d31c1c403467f8cda40449288dc51b8619fa13fc27f25f120feaa791d289fb00d4266938289eb13f427a481d903a44a42009106903f346c40f47f18e0e1fc2411c241052d207e8048145028e3d9240ec3ff0806443240cca890ad629fa3f8c139280e47aa03dc64900f51f660e5863704a91f166338e248cf30a9433c47b38b161c2c24c85c9144d0d461cc8351304d1e76261856912791e5e38c8657044a488a3c9c3fb1fb11d8687b8ab68e874d5446f4715957a2ce46648eeb17ed1a9e3158ff88d4b014c02c903a8d3f49bc61e46838b2a195452c466f8e0a5b14ace83ef2045199636b97cc8c371b5c5e586e31a29179611b801c84a718c4153822504a516fe2eb8eda8b6f16547e6453f84520e64a2145239cae59c226dc175117d) (q (ReplayFast.packedGroup 6 0x14c02a80750c421b3c00d977d06ba02d41d182cf1b7e087c1218189016502d602a8d43154e0164818806300ae0124009803f2aaa498c68340a980123abc55383a11a5d011e553805900aa1b0c366859b13d233dc6fd89ed13c62d8c4f3401b954e166c50e8a332f423aaa004c6cf00360024023818b02fe02a46b491d7016a0c4cbd340a980361b0c00480470c2e02e40f180a91d5d02e6004818901d502a63498134808f011c6b480090036183c35d80a90ac606240c5817f144a1cfc08d81e30ece167c05c81d90116615208dc59f06e211c40ec93852aa502e66948e5b04fe3aaa054c0470012166c35d85e9031649a2023c0470012062c07581e3017202a4aac83a48153188430782711a522b4c2ce80a911f502e602380eb056202e2075c6cf0d761b3400d86c3001205fc2a281db0ac902e6004818b0efd02a600996eb1d55011e0c48009808e37c400491ab0152011c1d0817481530e7400440478012006c36186cd0d9e183c35d818d0306151402380a90d26116c39f8564815300240c6801b0306011c35d9269003600240c681830152011c36786bb0d9a1b0c2a2861f0aca02e4aa98d712081011e2cf93ff008e1b3c18c80eb2ac62ed46f48d811b76005c2f040eb8b3e4ffc1d1831681531b3c35d86cd00361b0c0c185451ad2063431080090b3e4ffc44f8564808f5b4471395528013004c01f86210c1e02a40f3804704e235fc0db80eb1a522b4c2ce88fb0012100471d811b0b4619b46928d65056a050c3f9878b2a6500262ce80131c0a36046a293fd040600240a18ed107864faa023c1e700361b0c36686210d9e1aec0c18545008e07740db40478d9e1aec366801b0d86060c2a280a9008e185c30782130d32116c3b385648427188430781e704da006c30b861f042651e422d8407286a125a109c04703ce1884307826d00361b0c30b875f0ed2158c6c941e78c3e006c36697350152011c39d81e71f4215920f3c6c30c2e04d63af87688153011c00d82b1015204d41d241dd9ad249242b241358b360c34205955a8153011c158801b0c3e1b34b9a8c16808f006c30b860f008e02a409a8697062e06dc6f180f508b6563475741358b36079c2f440a9815206346bf8013007e37b47618d830d96100471d8dcf1c3a013c75b40a98036011c30f86cd0d9e5b24ab28cc504365cd40c686210c1e09bc30b86c30eae3afcaef8e351031011e75f8e9b0b0e37b200dc01b008e389c23a90310fa604d40ee81e30312062c0bf8d3904261a4c12391d7048635a415b8d87252a02a421a8dbf00c623242338d20848f04d40ee818b0d9e0c4cb4f42139c4e3694a1d86ed048d077609a801b008e389c23a90310fa65a8cbe081dd07421a4cab18bb51bd239247028017040a35aa0eec135074e04d400d97c1031a05d66f68e4b1c0e360c3cd8d46826b006c0238e27073a0e8c6d681348153187c31080a8826b006c1d18047073a02d40258e2708ea40c43e98135095a05d209ace270b3e4ffc18b92891c1e04d46f640b58c1e1aec05a404780361b3c307859b0d76077451280471ad21cfc8eb8d85063a0c4c934969f0d9e0c4c00983b924ce558c1098bb519ca370474c8e491c0a36046a280170fbe0814220824d00122322023c1dd144a006c00983b9063a092c10f818902fe3e04023943b23ae048c37682c50aca270400983b90ae2121c2888418808f004c1dc801b03ba289418e821f1f0205fc0c4824b008e3d9c28840479e3e339436783131cb634f40238e70843f092c10f8213af825a8cab180130772499c0c185232a461f4c1098bb5057e4a546ab8a1700c635ac14c42139cce37a47248e051b0236ec00b87df040a084a291d7c12ac6004c1dc8db31cb639c41a486eb2a962dc218ec1dd0036092c18e81891be50c761d186170c1e1a5418b833d28750c5e761801307721b3c2cd960b0632367c5d941dd803646ac0c586170d9e183c0ee831704960e8444d424b8b365b446c28eae83bb0e7400d40b587461cfa025c0f70826236200dc01b016a35a40c4818b02fe158c18e824b03c611d453585231a7211ec6bf8013007e167c4e0804b0242077457a926301d5148e35d8d7f1ad255646948ad30b3a49a423d811b1aba36ac6a2424b944a183c6bf8d69002600fc1dc86170b3e1a641b8847103b2407c0ee938505d6048469c89c11d56396c69e811b090e092c70987f51c3d11c630786170d321b3c6948dc106262f9c2ce91c702363b521b8c60f0c2e1a6400995591a5237042ce811b1cea3a646a28d8d1b750c7600d818b016a1aec2cd92690bd109fe2ce811b8b3623ecbd08add15b502d600d80130772185c30f86210c1e167c05a818902fe09c408d81e30a2255b47c0808b082e412c2b281d90ae61da4365411b816a046c1d2424788f6270208dc01b016a062408d82471afe55640758d29288211d4aa08a6b08ce56246a142478c1e185c34c86c31d5e5bd43b4411b8b3617a408d81e7ad921a4208dc3a50b36183c310818904e2167c9b1817f0c3e0c34205954103ce046c6e28d4283cf167c9b18e01040638aa08dcd231afe004c01f877d2316396c69e96ef1ab502a62f6847b015103ae310860f04da004c1dc8b4e816b062c00dc0b50c1e1aec075873f0ece006c05a80eb1ad24dac2b1958d1b3637c2075c38f016b006c075811b08e2) (ReplayFast.packedGroup 6 0x1d9cc1b977521962dfc1b48a9e8ae731042b985d7187515ce2608c288a8b22144aa923717a23104bf980d5046e2a7c61e85950ca6169461f86312ff61744459841b302a0f6468845418a8a195c3298b17046e30f229fcc430a7e2dfc91b8bd12a2231142a08c3f0c5a573419b88cb162e455c0f88237187252b461e4545942607c461c4541a46e2f44a888c45188614fc5bf836b05a61b8c4cd8c410de250fc58b865f057e150446e8777292245c43978629153e151c1c5975718164ef4000833f0682412c6d74541933607b411b85670d3d14fe29f9511188914fe1c38c430e8e14fc58b96cd17a23bacc04833d153e1da41638e328a7f1d1c1c39809067a5d6a291c4bd0a0315ac3e241f1aa2231142bc842d0e46266c0b594090406150426881f10a8e158458b8c430cae0e6400b8929153e2dfc1c88c3b245a30f419e8a810cc60ac41d244f5a4de2d5a260c6f12f224f9a256c62b1289080637982008953164c2eb8750892f1abc254447190e21de443395270b1a162c076925c88cf175ca5844318ad2130c9c0854927ea137220cce812c290f7e31d872c83df1c14ace4047a11e07bc0234235846a42121e6c6d729d50dde20b82c9198d0dc61c381dc86c31afc194435f936e4c1c01a435d96d62a341b58a7a86b75d340d34351846e320218ecc7723c6074a125c72502d20dec1af917f06c20e9c1d486c70da20ba4791824b031d0c6632781ea862f17242e8939886271b8436f8c8e80130024280402b801200aa186c0090d090c0e00484f485f3002441140f3801203ca07cc00901f1042600481088573002489140a18012028215ac00911d10ac600497e4855b00241e64299801249aa14bc0092bcd043e004810e84ff002414b426f8012563a125c0090605091e0048626843f0024369421b84524b9a109d1e91915081e45d89ee840b1b5c3708ca4840700b40198431117d08062ca85d10905079ea37801c83bf1b14be641dd867a05220edce29116d003e1b5800e83b3195c29f41b98cae0d420dbc2ad091d05560aa869c810b152404241758156077a09dc0d91b55006e045801a826b039c473411b8aa647c492a86a1083a1aacb95852a82271b942bd40fb8cc63c6a075c62f1dc502e602b835a816b02a4b9140b380e6179a054c5ff12a502163728d52808f38a47f6401b810a130200bc63b06ed004e1028b1a8013002400983b90b36167c00b807500ae0164553801b1bc25c4c6f48a15238a07646b48a3b0ab241444d1401b802e01cc03a80770012167c023801b20a2076428d8aa700b2015c009859b1c02385c2d18a148037006c00b80470166155405c401b802e02d400d806389c633da023c017154e01546d080531aba04fc02b80091d72016481880630092004c01f944b1a8a34ac931401b954e0164818805500c6015c0248009002600fc6ce8e191d123ae409f8201075e16d41ef8774802f002400983b90b3e011c00b801b1ec6104c828956d01524e1428d8d6126ce07640a984d71bd21ebc8e29517172102a6004801b00260ee490e9051008e3d8c2098f61086a005c2cf80a9270a146c0ec8153029a1ebc08981812ac60be45da40a980264e1428d9367029a36046d08585078e3af4a918e8a8037005c05480090b3603ec00d85550a96046c50f81348153005c02380090d7614449b5938526ce37a42c48e992b1a45cc6879240802f00246f08017008e004c1dc851126d64e14271936701d6023450c84131d123a4c6788051075e285c6ce813f02763d8c054413b80a2004c0048eb9080200fc22082951a7e20dc3ba820d0416081c6958e451c5e264470140a98026002475c84011bc2005c30b860f0b3e02a434c817503b257f409d8243057234fcaac92951b7e23220bac0130802002401f83b90b9e380c1e48207263104ee00481b92bfa0662075c01300124d9c75c8401007e04ec0a88153029a35ec7228d9d01fa083468f40478012004c1dc860f0d7603ac0238f61016a05d42ab85491aee544c93681b7030e1d120dbc59b19d607342e68cd882eb004c1dc8009008e03ac17c8dd6808f166c07580b501f6006c2aa854b0236011c09acc7f0b9a3202023c0b511ca03ea00dc0090026166c00d85490236287c023411b91ca414a07dc0091f1d03ae755800900260ee42cd85e905f2002407582b10c4503ae004952e8173008c01089c7139e17344e140b580123a82059c59b135e268c2e6899e8153166c6298c552f423172023ccd30b9a311a00dc59b2a850026004807300ee146c0048057154e01d42cf801b1ad20764707805920620154031807300e2012403b8013007e350c757873b0ac6006405a401b801201cc03b851b0012011c00d8eaf01521a4c07d40a98152002402a8d43154e0164818806300ae012403a8013007e1884307859f2aaa02cc0c4827103b202d69318ce481670024023858101523abc0048047003601546a187690166340c7cb40b38012015c553955500b240c402a806300e601c4024807500ee004c01f83b90c3e18840c7845b24c60064121867e8153002403a818d037202a41d08057154e383c02a8d4300b240c40318049002600fc1dc86210c1e09bc9318e228153002402b8aa700ea06e402c8db68037183c30b8009154e006c34c8eaf0746511200dc0a900123abc0238aa700b240c403880570092)))) (q (q (ReplayFast.packedGroup 6 0x2e1c24e8555193a45cc5d0406385f65eda00cc01901c63cba00ccf1300c6006495c8f168033018c02a8f09027e01647a080571e3a01cc03a803d03f6006479d81352b8e3c0c515815504861e9408889151e8d04d602b8f1d00c601547848ecb049a28ac110401980ae3c740fd803d00aa3c2409f80591e8254241fc80191d963f2412688c90efa28ac222918b1e063d44ab8817f1e15006600c8f0300c6571a00cc0571e3a07ec01e80551e1204fc02c8f4100e601c403a80771456055412187a50032245421a8f4708b60f1c7a8406380c60cf479540e39e26018c79580571e3a0154784839d1e6a04d4062406380aa3c2403180e30282468c781414181c6018c02b80551e3a07fc784814102ea05ec7898f0b19ba3ea20bacecb007201647a0802702ea061c1fe83f91eaa565c79d418781c6015c02a8f1d03fe3c240a095092b09038e199802500ea0bac0c38f1703ae038c133825f0759038e03a82eb004a061c78b81d700c6015c02a8f1d03fe3c240a080591e823b2c01c828b1e0622d417a87b11e5e097406280e307aa54a47aa428b85d6571a0c3c06300aa3c240a082f705e63c0c797818702fa062c7898ecb1e163d4404b8fa90f761eb42a5903e80c7018c7a74221ab8e3c0a0aac2fb123503c68f2913e818b429c0628f27200a03c48508587215a067c7e880e9044234cc7d340f1a00a08847d3813f018a3c9c0aa80f102a2054c7ba908901fa55a43d687ab0f421ef4abc920d211a3ba43109097031a167c8554221a14e03147939005034242b40aa814d01e2410a062c0c51fa208847d3819d215a40141d481850b0a42aa110d005027e429c0628fd101b606bc3df918b07560ea40be8153030a06047ba862321563ba4ae190a0818b08840ab80c52122068c1429069063e0eaa110d005099608847d3813f0f2a1ef4a4242218516401426587950f7a036c18f82208517031414d900509961e543de8305200a036c2659069076640f43cc845d0f2a1ef43e8830705860bac030867b28020a2c0c490ab0e823ce48539173101a56c47ad430782ae031418391c7034511763ca87bd08ba40121d9d00509961e543de80db0766117689f8f748767401426587950f7a036c161830b060b586c84442c3a00a471c1408fa6844342240a381ae836304fca0d4155af4a021c041808b211226b410c822120d242bc80281b102aa0b0c182909b0a2610d4313845d212e3d6c1d94513a14208840aa8219207a020c0458087135a41a428986279b3242aa289c1f903063f44289814303123dd2289c0e9007a013c3be87750f9e1e54b0b8f27286a06240c682431eea36a48464305a112022c80282c32142161c85690a709ee144a161d089043208840d886211eb6425c0aa9005215e020c0458087135a41a416184b7086a0c1484d83b3875e20e4ac84305a11206c4310808b200a0b0ca3c90ab08ea161485642c38432088484b8155207a00f4041808b010e26b4834804f215e07e495b865d0586027c33394351fa23c9ca0b879910521e04ac8813f21363e9ca8390a682ab42bc201840107fa428484b909b2a360ecc0aa41b1a11240147748219207a00f4041808b010e26b483481b1044242bc0fc90910cde3c9c1828fa703363f4485386270d0a050c7ba880d212e3d6c33f878d0fa250ccabf462788060ff4313468581c241a40279262860b4014853813f1dd2038411090af0106022c04389ad20d208640fc86851eea0c140d74685a07a00f4027880d212e10048e1877d0f621f3ca0d95f91fa205f4145467f9dd2024c07095712b420a2c0c590aa8cdf038483480912b2a1e643ed94868c4f189c850466781c2036c77494351e4d18a6a2380b08c4f11dc84d4623882644fc182c3050f79188622c96fc8c3f1bc49cf46178b0e42ea0b6c2e902da4c12307c88d10da216c8be82fb12a117fe31c86c50e6514ee4dd89db142223bc517445f8cce117c29d936e8bdb159c92745e9818234c22f3c5d10b96303a2f1cb0311de2c022e7c5cf17ea0dbc1b58a908b9f301c5668369175d167e07e84d70239047e1b7811e849f18ec1ef9621049d167602a913c8b3751ac32395b28af754443b444538c9a114a082c1f1020a1584615856918661bd42a38c2d29ce11c446241058ae60414bbc8c6c820b15842b981f10af615a4bbc8c5081371bd49c0871b0db612ec90c8859013614ac21882d30c0a22ba04dc4bb24322164296852b2f9e026c08287b92ad115ee0f886f5097614442b085730af6150446284e12ef2316a2bdcc510ec6178c1c98ead1d622f4c5c0886518a6120a2b9c1f10df215142bd85470ac215b42cd857324aa237c47188750a8231342708c468b3715140f8838f09761be438c871f0ece18fcc1b851121c63ab491b83a70cba5dd41d494f729720b3482e910f01423be41268ad515162a942418a788ae715b425d86f903a626a44d28c4b0db615ca2bdc38f2f0615ec4d58747157915ee2a281f10af6306446f88752d3a314c382856d0cc65d3a2bdc747135e0e3c55e45738a82148c63388c513de60ea2a2c1f10a8a15b41c786f9186260dc93497bb2f7a2df436a85471856130c91b80b505a62f3a2a2cc330ada5c0461645418a9211c229fd6c500b219ba0f8c53f2ef2311429f8c41246e2f442a088e1071e07c461c856b0a8a2c5c1cc8573187e) (ReplayFast.packedGroup 6 0x3bc1e890ea809301bc175802121ea016487783fb00a6006406f805720de01547da82830cda012401d83db027a246c880879f0f4a1e5441e88fd2386505c253910303fa3f5c2ac84350c72031487f906d0cfa14dc14d406f804243d4141866d00dd07ee06f84a7109a213c3ca918b282e57047eb817b1ddd01be01380772572413c03783d321d501be02b906f03f600f402c90ef00a6006402a8fb500920ebc03795c71f0903be21e844121fe0624777406f87f6037c09e80ef00de1e4c370882f249a0f72141c0210506015c02a838f24d21adc35f83308507014c02c902f3042017c49b828305be1604534428380a60164c10842d141a1c6c02f89370836340c4d9865d205e159c00c80571cee41bc14482832c92241431e860b10e20a6216fc3990586263a14dca09135e47c4937874f0dde28da14cc9b3141a22344e94021a05e160401087270ed20a64010902f0ace1d94530805900a6340cc1089af085a28248f88c010e96195c14d89328533008414c87270af50a66010902f1a060a6c3b28299074638a214dc05700a65db214cc7270ace014c02a81a302ae05ac6de82990dae26ec30f899c85331c9c02a8053034605ac6de81570dae159c02b92dd1196491414c8f9707810a6649d920b124d0086817830700420a6c1618298853701cc038805700a601d403b8a4f0ed219843aa85f114760d542e88f4520f243cc142829a8533263c3b2856714d20a6447a8a3b126e165493788df11c61de416f83b382d65f0a16fca0d10b60e64378871d05be274c4818523097a1c0c96b93550fd900863b38020818728444b98399124d00863b1802080475e4c9084021871e0ecc81783c70ace01c40108023088a1584b9c80c302d60652222c44508ba28bc4cf89c30c9e1bc44be445d8bae5c0429d444580e601c403a807713f226fcb71899c80470ecc81783c7004601cc09284450ace5f0c0ab857f0ac2151c082845d142225844fa445d8c9e34dc7b64445871e01c44e4935f0d6e1afc90743c78ace0ecc4d583c70ac228044e5930d14390f1e1c7805900a60f1c47c8744878f287403a80770be6016402b86b70b8a272c5af8a3287670e3c013807707650c1e1838a5b078e074a1eac2d303710f1e81785670af20f1c50489cf239e28821e3c02700ee0e3c4d783b3a696108c39a435580b2014c24e8ec113650c1e3b38a5a860b198cb0342df8dae1b6c4e942c382d25f0a14dc8f5126d02fe31580be8533016402b86592c0d0a2e0ca97e30331097e37894e12a1d09761c38a80849b03d4061422f8bce00720ffd4af2bca02b20efc56925d6152c4369245069e21dc4bb942683b3161c800418780c20b7c10f417581823d5a0aac5cb08c905062a6879c826b1724b57405b80b6224445380d5026a59cc111949c826b165432685d100b6223c448915b114e106c59a40f98dd25b0a015c6430e4600ac07c40e3885a05ac2bc88be815b05045d68135015a2f240718141175a1074c238b86828302b48aa8bc8826b2e542a484bd028205545e5856b228e04d20aac0e30eb905065ca8549097a159c295887106aa04d60568bc901c648dc5bb81ad07322bec2d2984703a62e1c0a08bb6822312f420e9320815b02b45d681112ee22bea08dc22f0531044608880ad175a038c08d8b87026a5c2c5e5413583a6156432880ad175a04d446e877703bd04d691b8b770732490c0b58134823704440e98651015a2eb491b8b7701c6157c22f976717962e8437c848903a623743bb947d172904460568bad246e2ddc071895724762f2c0b58111170e28144fb8154815b05d491b8b77015a2bec1cc865703b102b60568b87246e2ddc2a6856b27262a141b693fb1196455c9378186815b48dc5bb856b01c602b44b5811b23e20e640e9926f15f611bc5de41d992f22e5209ac56d026905062b591cf1729038e0a080e3231a2dda0a0d1dd01c70504071923d175905060718bad03b22e1c20e814117921d8c3b38bcb03a608840ff8bb6844315ac43788e1177614aa0ffc59302822f243b18bcb0ece074c327849d0c5e038c5d6841d0e36480444293a52ff65fdc33b82231abe2a120ecc1411792255c2b181d906ce4d2c35b86bd0d7e1d8c55e81eb82725e1a0ecc1411792038c5d681eb0ad607620f5c1411792158c4ab8763071e2af42bf90e483b31d8c5e54141828205d6a888bca828305041b68a8501c62eb40ec97f315f60e642b5817483b3195cbf98afa82eb038c5d681eb17290506a8880e3175a15343938bcb0ed215ac0a08b870956108c0ba8afb08760e640dc85f9035a1acc8a3417581c62eb45e5856b015a0afc5139729129607842de83d90b762ef20a0c0e3175a2f2c0a0841d0c7230540ec8ba130322bea0a0c1570282074c0ba8765179505d60718bad02ea159c0ab854d10fa453c9378afb030f08dc5de417582ae038c5d689570282074c3b28bcb0ad6453c0f68afa8283038c5d6854d0e4e19b44ee876911964914a9395a91741038e0718bc912ae05ac0a097070abe14bca6e8bcb0ed22af45bb89f70716055657d8eeb15090506071857b01c62f245c38765179604440b98b76822305ac0888135a2c62e82088c6390ab205ac38b84e30df215b42bc9807172a144436284b92e763f8c75293ab2d7a2342071c76703a615840568763071e2f2c3a28b9510aa)) (q (ReplayFast.packedGroup 6 0x30cc11a8c370de207cc5be923f162a48dc1e98bcf06aa0f5c54e836b2eea1d9c61a4235a50a07ce0f98c370dfa57120f9cc330a8a30d461486f516fa07cc54e886b2e922f3c8598b1483e71b7431d836f22e223c4468865710ea2c54b5d968e806b30c401a9837186900d689d8427186e1054391837f179e1c1477f84d1099e5dec61681f503e618cc58a803508763bac1b38a9d058e08d405b975c884f105437e85110eca17b43ad441598520d442138415186d109e61986d72741105639385112482159499743d38ace2b8a1e8c1572f11093e1b68227049d0ece09c93e286a30f4c1c783d101770d4491b80bb17c50d461a883b319110d461a8875887670d44bc18c83190a31fc37895d107650d461a88aad082a320c16383d30ece0ea220ac3d3084e3224642856318560ecc470888508ce31fa1d9d23717c6543c908839908290d461e98427191232142228c830c9e0ecc5c7846511c222142b18c2b2962605c1a882a71651119660c913b18e10ece378923717c60b4c1b4943f16520ecc1a892110ac623847278c2a88bb1bc454081c10b7d111612183d3190a109c64486f1246e2f8cc1b8767171e31fc1698369039650fc8268b2929765fa2213d77907a748dc1e98be2882b2ca41d9c56d07650f6e2b6968f280649ba1e9c0bb07a3544464443c7a39252a425443518b921744a378c808177321c1a88b2901760f1c21d40bb990e0d445948eeb155a1d1c1b3836b01762e3a1a8cc8706a20db41b58aad171e0cf4bab435186a20f1e643863318fd0d46643878306a223c41d943c18dc623c21a8c65306a10ecec358c70875f0534141435f8cae5aa21aac36907ad07ee8a291bd07de07ea198c4a524c5061e37a8140803300640c3402b803200aa071c01901c508d600c8234808f0064023430780320d7a101c0190405012e00c804a85db006455e41bb803206ea16fc01909f90b1600c84da83db00640f642c380325f22151c0190545000600c8000857b006425a429b8032423a14cc019213d0a2600c846881f7006407d4177803205da142c01911550a0e00c8736848f006495941fb803227fa0efc01913f5076600c89f683af00644f541118032275a077c019139903ae00c84cc81bf006415e40c380320b12046c019113901de00c88be806b006401a407580320232039cdeb213901c630b90be80df1bd42384067a00607647ff405f8cb6091a029c64f1fbd00862b68747183213d200cc021003212641d9805f0df215b402989bf139e130c02b854712065eec4e597011385014e01080530766017c2b686f9003212640338a0920be152452d8c9d03a65eec2b18573261a2882033c0210ada01cc038807500ee019c2a389030a920e3cbc18a01268627e2033c6db00321264010856d00aa12ec37c858b004e327443d88770cae21d463389270e162834c188a0080bf014c0108019093226f44f689df097a152437880598ad6015e7c9858a80ab1b842ab90b680a715fc029986880933504a874027a3221d2a010c0212a22006402c80530c323794af98049095646c40138a3e80930084029951114c200640398b1f13761a942168a1103be27d4aa3859c80435444010801900b2015c03a8077009228fc02a84790be6170a02ac05900ae1a34bf04049aa2229842b3802100321264013876714d21b5c68189bb25be156446a87790b15009ea888a610032126452b89db095a28ba012c63502210086a88802514d2009c4ed8049004228440128a690a9a009c02a80732c0a44da02ac05900ae57ec3988a3e804f0084508802514d2153400c849900e6016402b805300ea28bc319934d11a622149a089bb1a06295c5118a3f0cc610542e140258042284400c849900b2015c0138077120200942b189bb163e0f444ed841d0c7e4f0c5178ad9078a4c8c0339073220a27d42da9229147d009601280752c1e60e448681d712ca28bc0e5906080430064010857100aa12ac4dd805f14d215844ed8cf71085017e00c8055095626ec01085670932276c466973a80ab00842b8801900e201dc25b88f30abe276c024c55719ee44da010c42d003201c403b86a51bca12dc213855f2ece05ac53f89db19ee2904534401980be012400c802100e6009c03b8055308e146c4d589cb07a20bb450e4055a05e159c5278a5700b20b0cbe183b3130a055c500854d10fa49bc3a98b5707324514497401980de0154010805f205e159c0298019009201c402b807512760b0c2bc8651158a264c50880c5045203ac16795a71376030477782851dc901be029806f00b240d403980770a320084029801900ae030c14290808187008487e406f80aa0084817805300e6016403b8579206a5f0c493892302ae22a42a385191f35017e2c0902e80ab01640298de680930084141804900de015402c805330421894131805300b2608402f842d0186037c4c989190cae40d4693896e81bf014c02c982100be197465a902f0ace037c530903525b627d206fc399058e4e1cbe1891111da055c23e406f809201bc02c80531a0660844dd805f123a0e64161896880df008402a40498042012402ac7012519012614187170042016402b80530092340cc1089bb083610b402f8639142224ec53086d7148e006473b906f11b6234a024c66d00420164013805300ee006487a90ef07f601247c281fb086a) (q (ReplayFast.packedGroup 6 0x16caf280b7072e000c323832f0236097c0c482310e3e0cf40828707018e03ac01682b72ef6002457180d0816f0e5c001805b0c8e0cbc0f9825f02fe0b6c2a39739027625240f5849d03820444b7180b684e706fc29f413b8006193c38c862f0c8e0e5c02d832f04be062411885472e721c7c1398351083a127498d8221110a19dc152859b005a088c9d2813b18e509ce139805b0c8e0cbc2a397390006127464e82a1093a15ac3a642a1a27632a2139c0030c9e18bc02d8647065e151cb9c866d072e1b941e2849d193a11744a48d4b03821a9c2e480852c9508c6118967484bf016c1cb81dc82230d445f78ca50e36107412f40b7810a33b2016c02d005202dc08841eb80b607ccb9c8cdb192609cc67f41a38dca4b8426c411b80b632cc02d8647065e07541cb8189058209aa02dc86b004f009c0d181f303d6046c00181f500b509c65dc96e31715009e0f981a303d6009c67641f58ac6158466d96e318a1046e001864706a22fbc2b08ca5192607d408d8b3283eb175c315871d0ca208a40fa8017093a19cc453917310ea138463e41f58c5603049b28499078d07ae0f981a303ea07ac00b856300b507ae001896103d631f212fc62f0bae097c59982b72fea4efc0e080ab297907d602d85630a8e09c438d81f30346000c6128c6d0c5e107424e97f316ce194411481f519fd09c613882738006083e317820e84e307cc001805b0ac607ac082405b83e6016a12fc651045212a2107c49d128a07de03f874c83e71d8c0f941f58b260f14425860a83e70e5c62c93da837715fc57141a38376068c0fa8c0517d6000c3a381f703e62f6a0fbc56b239e303a0fac1a3015a06ec001864f072e191c16981f70ad607d420e862f0a9612741109201110a112cc0b8b5d01560a94138822314b21abc35480b483eb15ac16981f50dd212f42db8747041e0e640f98c5f2e922c82107c7470e06055c10781eb0ae5083e1cb85632c8107d63a381f483ef000c3a3805b0a8e158c626849d193a07ac65741a3834606ee3a380268347068c1a881bb0db2000c2eb862b0c9e0e5c509856b11c2242494388850772169ca5881c1002e158c17341bb83460d44001864f0e8e284c47081bb110a52c40fac01703e7158c02d41bb83460d445f288e10de2000c32787471722551436e82d32e9215ac595822900b6151c2b180b5092e005a0d1c1f303461bc4001839703764d0c69b80230b9217440fa856301824e4c5ff8b4105a65e6418841f5affa15ca0ddc5670de2000c3a3805b0ac606ec08297db1ef906ee323805b037e5fcc1cb870702722b8cbef81a705be060c0dd919705c6034419441f383461b6c0018b6f03e6159c6cb97f315c62bdc5d483990ba2097a0f9c0032e022e9a0d1c003034607cc25e86db0de2193c38c8a131e7e15242b5852300ae237c16b84a510b6164426e41f3800615acb808b70834712f436d86f10006193c38c8a131e7e152446f86b126a904ee07580c681a34064107827280e301c4804400380060e5c3b397728137214c04d40c78e0e0ae2001d511004e07ac0018015983a33a42b48cca8007016c2b181eb03ea1444013854710d6074c1cb864704861c9c38f97f303e607dc02680c701a204fc09d847b090e067c6da8fd31b623f747ed849f093604b414086f509ca1ef43df88370f56206c094837506e6000c00a848324c617541ee413b827e049c0d1817f030645ac14087bd0f560a84ab48f0081a33f2c0c1819f1dba04ec78840c7824e055c0d183f7056a031c807900b069230848bb8b0c818f34cc063825901a107de0fb835119d2300c5a28cad24620d7a0fbd37b25d221c447181f719425cdc50941f7a5d221b41a7930d2cf232da0fac57318d107ce81390df21f224f40f981a71fc6049c1a48be917ee59e49798c0283e705fc0c18f8b1dee483409d87bd1e961eac0cd95691f8107ae02d9221030606ec8f59757129a38cc36882e3058258b40fb41bb82ce04e438397850c8e1af40dd83a327a9016e1cb82ed085200d635f86bd0d6e07aa013c3970ac245cc1764017802e544461b40179866005c58a8035272a2f3c02d977b0e0a30bc89d833d0de2009cbab8545153a30d41b6845080b730cc00b8b150de21c6401381e103ea30bcb5a889111be19acbf99211153a159c318805a806b30cc5be8017162a00d41a8986b004e193c61485452f5a15bc61a88dd0c5a1ddcae595cd06ce574c5e74035802e5dc458a4017802e009c61985d71859005e013864f006a07cc5e7839905e60e241c28c35002e2a72179c03505b207cc5e78399004e19b461986f12a1e237c61696291ae907ceb6680359866009c5be81f3006a2f3c33686f12a1e1b7449284d511c20bcc9438c2d2c52169a01ac02710d62a7431882a71cf61bc46194027986200d46178027306e1d9c5be8c330dba16941c797bd162a49a41a886550d6e30b4ae285cd186e15ac386823586660e9a0f9c399246e2f3a013cc3518661b5c01a8c2f0de630c40f98c370ca608d4614856d07b649bc2e985d511be237447188750eee1de4013854705da0d9c1c583df1539009e36b89951332009c2c680e91e6508d601a8c2f0ca630d436b86f32ebe0d44920856b14264e7c8b088dd02ae1ddc39493a3153a45fc5e7913b06d62df20f9d23b0eca159492086ff0a2244da01acc31006a) (ReplayFast.packedGroup 6 0x107492285a3038a168401e82d304861b9c2c9871b097a153c446966b0f0e05640ad814503d2139c1d8802509b2217442d920111a24fa410380e52ade299c3c441e9828a07ac08b80b102060474922966b02b6056416986e70b261c6c25e87870a9e10742d181c50b4200f4121802509b2100c42e885b240223449f4820701ca55bc53381718f1a20a43b783b10b620f820a2c0030161047600186e7186e12f42d185a10a3a31bcb65836b0e66234442d84d8820707ac16980b10dce147408e85fb0452040c61b8b25000631bcb65836b0e6623443ff975905f9040e0fe9245023a08ac11686090bf607ac16986e7010a27644ea81b30aa60dac10388d311a24a1c3ff85a906020bf41dd814502e2040c07f853082e31dc4aba411d83d605c425e8017023a232c128411d82e212f400b8635083a27544ec84c7098a07ac16981170dce164c38d919b243e06cc2a9836b12ea1ccc1ac88d102b61ffc4ad8301041a051408e879f0fae1dac3c285af050e07a20b8c1eb05a61b9c2c9871b03fa05c43c341fd816207ac44088cb03fa4fb4128c1b3040f154c1b585fe83fb30dc0cb800318dd065e169836b255505c60f580b1022e05c437781170b261c6c20e8635243e16b40cb8085036707f465341978c6a1c6c2c9841d243e192c0f5924505a6045c2e486e70aa60dac2ff8531132e234c468815902b64a1c3ff93ed0b520c0417e89d919360eec0a2811d0b821e7c0f081b30ed505c616986e70a3a30dc0018c6f0c665b2c1b5873311a21ffc12f40b1822e07ac37385930e3648dc11c84bd02e226e44da8aa917be18dc0e582d306d2089c103826d258201ac12a820b042a065c05881190f1a0c0449687db10021fec0ac928723361e1c2d494af077a1dbc3c2827b04a109b61b482d3039612f437387e50ffe283c12fc2fd0e1231b210ac22706d20b4c0e58637097a1b9c3c0878d042a088c12a87e50ffe283c17e87091fd109462d981e88447065c0584215844e0da416981cb0c6e1b9c4968a3902b602c2103c5dd18d9065e1b480930842065a0b8d2370472045c0f585c902e2081c9e89624840f147455c930c82e3072c042411782e230dc08b862b03d61b9c103888111964f3455480032e2231ba103c171022e07ac103923717bd081e61b84bd0cda1b9c2c9871b05a61e1c63686f30dea318c622922907e64f4410a93cf29a907ce2a488a082e307cc08b81eb03fa329c2a98d19156e1074336886b2fe62fbc599836b2c5608a43bd411783d6045c6508017040e329c2a98d19156e088c1b58bef02e20de2111c5531a322adc1c582c70c8618d4373873311a64a1cb1f81c104da22b4bfa8223017a2ccc3418c9b08860a62103c11703fb48dc0018238822f07cc1038549136a26e425e81eb0dce045c63791e730be3844940889311a207241e1887910b6162c26e80e902323f6208bc549136a26e425e86e700062aa431b81cb279a068c440888911160f0c1de92450ef2217c3f4852b09ba18242108119022e16342c580e9094e3f64428884f0ede462c16a87852b5a07f4128420783d6081c0018aa9279a4a1c4618c6d0dce233c03f420798de152425e86e723ce617c468885b10ea137417b871318d907ce25e854f0b7107ae5cc8b8b097a153c28e930d0b72362c2e493d12a19065e25e822705a624b41ac8813102a4a1c4388cbf09ae14c208dc547307a414a088d5e51641031e36d86dd0db22e4201bc56108bd00b601b8b11160604440168b00806f008c01b81eb0ec64eec583402d9606008c01b95e51622155c08d8196804700b401b8023160a2c3c37a891712262c4c0f98b0d306e2c4436b80c70e9617d458181111836015452689ee818f07cc5868037306e031c588402d80462c142b6802c832f58245864037806e2c1c0cb9751162500de0cb8b1315de008c5828b0f0dea15a40f58b110a9a2c0c2a0960911aa00dc58641eb80462c142b48b0f16e62c04581931f1611065e5878aef0dba008c582856d032e2c1c9d08b11040e07ac5864207871e008c3b39847160614445808b090c1e438a0cbc1f3161a081c0cb801c840f07cc58697bd1622008c582856d018e49ba0f9c023160a15b458781ebae022c220cbc023160a15b4587819711be5e7c5814197af7a2c4432c870500462c142b68b0f0dea1d2c2fa8b030ada065a09ac54d0e51046e3168b0f00462c1437a83cd0bae2c22088c023160a2924584402daa222c4a011c023162600b4586811116222c3c5b98b0316025b8c584402d8236008e0888b11004600b409a9173160e18fc336876703d504ee36c86f1027507ae58786f1122e244c39e8b090daa2c0c09dc4bd0a92148c9868c67040e015a09ac02d22e615ac583402d82222c44271802d0ca60074b5781330b922c24583856b0ac6178a016c11116222c3c37885630ac22c0c580897d160d008e5878b0d026a16ac2e88b030046159c2b58b07005a20fcb9e4135961e2c34271801d2d5e04cc2e48b070ad6008c581411189c62c3c0888b0d0c5a2c0c2ab948b10c2234443a813b16261bc409a926482772c3c0888b0d1606155c430801d0afa2b8a088c11102374a145894111961e1bc4baf8b0720be2c0a063c8dd0eee2c0cbc58b08816f18bc24e894480b7130c2b785b6801315748b98008805b04e43f8938510d100262ae82ec8007))))) (q (q (q (ReplayFast.packedGroup 6 0x19742118641010602c42bf83ed092610ac04e9719022e59a4069827f2e0a030417c81bd05760c0a041c08324e102c601e804101621524c208ad901ca2f345d286330e66234c46888cb0fce216c922935d03e60ee430497050156030454482550b4620c405640e5807a0104058854930822b640728c2717fa18cc39988d311a2232c3f3885b248a4d740f983b90c125c1405580c10fb22a6a072c03d008202c42a498410956108c32084bd15b204640418aed01ca18dc0d183b90612144472e90471dce0a5a08cc4ab0a9212f4319873311a2283c08c80c107160b1c1ca41198c66152439988cb248a234442d88d30fce12f4288811709b2159c1dc91592e0a182405587d915d61bd456141178956108c320842b2a160c24a12410382321372072d6d3179903460e58593255634644b387090f0d01764418c208083040c15d80e501a20174058803d022e01046138b13184a154432885d712e239fcc2f8a9b054a070406088fe808321ac08e8d1515d62d9c2a8836f273a5884020411d8bae098c0ef811d1a9a2bb49a78ac2823b2da49a78b3e822f0174089410381ca034402e8103022748dc6104103800618ac91b8b13184a2a6c441965881cb48dc07280d100ba000c54d81cb184230942df86f30bc90396068805d016200f4bb48c270aa230849c98a9b1a3217242e581e681a3017491b8b7a80bb02c401e80d101ca2f1c544805d0ac64ca41c786bd1796175c0818aff14ba229c43a84e1169a2e94b168bc0820761ac176405d951218ac1a38ad924e22f342a8873311a2216c1a7805d023a2bfcc358431174901762c9862b15b2154439988cb097a234c94387e70206070c8cd895f12c61ab43e6805d02ae05640ad8113083e1dcc412811715fe04764b880ac822f09dc1cd4113a48a1c6c2958d670ace45ec57f4103ac7e0aac2e485cb15fe51bc5e040e581a202c425e8ad90b261c6c16980e515ce294452a863706d2089c0818d130aa21ccc68c82f112ce065c46988d1078608343c387e70ffe1c240358fe90601040e06880e515ce0da452880b1007a158c994838f0a921adc35f811281cb03441a380b115b200f421a80e524e218ac169854902062bb439988d311a2232c46a928710b6466c3bc805d02ae045c0e492211216241c2a4851d15862ae4b0c93f926ba4b1408c83c30661045e3ff862b0b2612f4227851d12b658fc1c187090b92172c57093d115862ae4b0c92c501d20cea081c54902061f943f3883511a610cc9778d148207040c8cd94af044e072c31587d9008201ac3c882228207089c0e5862b05a622043f087fb2556290c9e6806b0602299c2ec85db02320852072c0b1007a0b4c06884bd15b2164c38d80e50f0e1bbc058803d0a92158c0689329071e1af435f810303960da4089d049063653dc194410395d61bd43798ac32c5a2b82072c8810fc2158c32284bd0a9203941b48227197e1f641dc80ab3021039645d8857110218ac57585d715ae1c4c17b84dc81a300f400180b10e3603945e682d30a920344442810302ca000c689939316d219441c5862b212a0a9433a85c904e65782081c003071603042c9818f022a040c2bf8cd1219a3452081c0c107160d6a068c0b1000615241c5803d27262f3416980c10c9212f456c85930e36217443787c90dde0344b53818e81a306fc001838b02ae0594a93852d19a2159c571813905be00cc8cb80d10509039601e80b101ca2f1c9c9838b15fe040c469880a820719440588551007a030456c9287020658fcb7691fa8207175c05640e581621544319803d01822b64169836b0e662344465885b233601740ab80e50716063c08a91c727f25e2466540e5816218cc169836b15b2154439988cb233601740ab88d10ffe216c4698885007a030425e838b031e0454072405dad2e0172072c64909be0c041dc85a303825c0c13584990cf102c60d99237047200f4058808381820b1c1c580828163328491b8239007a03041c59393166658ac05882a5010701ec0458083053102c691b8bef17320dac65285d71b1100f605780b1007a21ac5f740af816203940b683810466000c057854f083a12f408b85c903d60b84982815702de59ac437810325a2190c29f95e11a2503960588003015e00f461386b9015e07ac25e854f0162000c01e8c27020659ac0ab838b078a1b9c26f8113108e480441a88d301ca4fb2089c54f0225040e1e286e710de21b4438928710b623549f684df01cb0bec2ff40af807a2f7c43580b0807b02c408b81eb0dce147408185a1007a232c0578c37000631bcb65836b0e6502be01e88cb10ae045c08185a303d61b9c10381b3097a153c26c403d822e040c2d181eb038a168401e80b10486491408e841d028a276407281b30aa60dac103847d254e234c0ac815b098a02ba072c14513b207ac08b80b1020604748cd85a3038a168401e82d304861b9c2c9871b03d205c43c384c5098e149428f81b3083a0b4c1b5820706b2234c11680afa4021dbc223844d0f1a0394057417193b2107492286ab0366154c103853111a605640ad9201088e113420180e502e255ba0f4c14513b207ac08b80b10206047420e92450b4607142d0803d05a6090c37385930e36130c0d987870aa6081c273853111a60ec40ac815b24021dbc223844d0f1a0394ab7414583d6045c0588103023a) (ReplayFast.packedGroup 6 0x943b381d30ad6322c55988dd101e2fac0ff801681af00943b381d3093a035c2b5896d0a96162a06bc0250ece074c24e803700062b2c06b8c8b11ba238c4078779295e02b408d858a81af159c2b68caf01ae47bc571878e81af193c4708885302e61ac4434085a3de322c3a98c190f1e159c5718cae806f48dc6024025b08e000c1c78037010a4e1c05681bf004a074c31f92690cba1adca5c81d103860da45528ab311f6035c307856b015d07461a88c4d159617bc66b402580060e3c9c380ad010a00dc01281b7159500969c380ad010a0e3c0db93870216611c0018aa51566009447d41c98b92592a0e2c1dd0159070e1c7803e837f49f4a7b83ac810b48dc5f58c0f0dca611c5ed8003152e00dc6028085039602b49ba81d3004b12740124037871e48dcc2385610e921d0430986bd0a7a00dc5f58bdb0ae2212201bc5610e92184c1c787410d7a14f4c2381bf0ae200dc2b98c6c837f15843a48613071e1d0435e853d2f7a074c001849d037e2acc2b880370aaa2afc64e8aea837f15841c79411007d05de0db88fa826f034c16f40ef826e19ac0bb829f09fe140c11d80ee837b15841c782ec836f0da401f41b3868a0d0c03a416582ca15b4a1641a3897a15ac2a48c671176215c36d884524ca03ec26e820d05a60b5ca3941978dee24820bfc8110a4e0d620bdc8d111be4cda0b8c85710b6455c468933682df33a40418cfa82db05fc000414f829e5a020a8c641081e105c1f2401982da0544046840f05960a0c1668a19058e14440b783a10d021a2424792171dc260841db84f909e602842178019051505be0a882cb0506023420b82cd143206da0b6c151011a105c1658283071a05b40a88189011a103cb82416d8a2205fc7b3405f8e42017a0b2cb4b0ad22cfa01ec03d18b505863b4803e82b718ec00741458c6e401a037c8d50ad201ba09fc6d711be237443a877726fe27ba09ec53300ed04ae88783f9223d04761b5803e82333b64931404f80a2013c83a411794e64fb2081c6e9020500962a78024820b158c08240f585c603d2085c0c716b903f638e848281f71c6c79f40f58e0a03ea075c18f1f2e066206dcd01010633ba06cc271178d029635b8360811f51bc56f406d818209ac5258257081a030a034c6f107321214b8b403fa1c600fc86d900d01d2036201fc0691f6201b47c1813d011e3f54052900d031e116c01f8def1e5d0296047806d0325023e28884e300da3e0c0348fb1201a516c052808f1dda060c22c90e709ae4342047c0691f6201b47c180fd011d029628884e300d23ec40368f8301fa04f409587ab0f7a403406d80a5241a3bb2052c183014a439a06dd2d5201a4dacac6816103063bb407080d980d23ec403680f11f05023ea9a87ab0f7a4832036d0e302a2403404790e70b1201b2047c511201a01a47d8817f1faa03640a8840921aa138c7d487ad0f6206248c5883b1dda142421a96e7011d036680690e90b0e436c0f190e280d304e4806806921d2161c86d90e301230534aff408f852a4342036d54721b501a650b90e280cb039c7db403f875250d4736825904ca09ba01dc45728f500e63368d1c801b3964032800d1aa201a472880eb1b1e00ec6b685970b2a11ec73084e907c620bc3da88b4801b003469680eb1b1e00ec6b680fd0072013401f4069801a34b40758d8f007635b407e803900ca013423b8d51007f0364048803e801b0194006961d1c9900ee72c81512a8e019201cc00d1c9a019401d8d6d007234b472c80f5081a05444c5807480cb394c6e580650b0e3982032c0691b96396472985891cbe05fc6b685111cb2394c0758d8f09c613dc0328e5080d3369c6e580eb1b1e03b472940658b2e1654047403f8b32165c3b6400d9cb2372c0858e53082600348cc8e36801b00346b680eb1b1e00fc1578e5e807f165c2c9806500d234b401f843507920fe4728810b1ca600346b680eb1b1e03f406d403f81c2042c72980eb1b1e00346b680fd007e01b41fc8e5101b711dc6a883bf1eed01a60858e53082600fc034818328f2116c6d380db00da0fe472884771bde354206dc65d1a2e039c06d8e211aa21a2c23980f280db03ac6c7804d00d23edc0368e208217372c2cb859300ca0ffc1e484411a5a00346b683cb09ae397c07480eb1b1e060c6d3913f0f7a1eac0d8400d80ca165c2c98151001a399420083c92a8e042a036c61d1cd1003600681e31ca500362c9859700ca003403683c88217394c036c441087a34b40c48e5e801b01b41ff83f91ca6394408c815103ae388420b80eb1b1e042c1238e151c6e0034706410b8b32165407a8d2d0216383413e841903c9042e2de84b1101101966e5882d0f5603ac6c780651ada042c08e81b11b4d042e6e5882b0f7e03ac1408d8e80cb372c72c882b0f7e44fc6e588270f5220cc3ea80eb1b1e01a403280e701c203a47108d2d1ca6012c48d859f1c6e0bac72f811708b6042c6fb411d81c205ec696411988ee3542075c0eb1cb1045e2cc859305ee0742075c1390a2101a62cc859500d2372c0a18147027e35b471b8d8f063e471c70694550b32164c175830b03a237da024c399054e0122072c46d047607ea04dc8bd013622ea041d237010502c63928297047a08fc0b484ab0cba19042bf80eb08560c1ca8582e9026e485c9849704810700f402098410956)) (q (ReplayFast.packedGroup 6 0x2f9401284331519012602992690092008401380250db6000c378874722aa300c5d58ac905a60da4a1f8b4530d608dc60e8cad00c22d5a029c0490042009400186f10e8e014c0139155016a312c6018bab159233545af82d306d22d5ca1f8237168902d68aa8021004e009400186f10ece169401f83a7066635f446188bb250e455c05a8b6f246a2bda05ac0b517fe2a441b28bd2816b0da491a8a7080a70124010802500061bc43a380273082158c35f86bd0db619a46018bab1592335417682d306d2072c4fe91eb117a0ccc3fe4049804a000c37887470092014c994856305da5d4c4fe8567242622ea029c02122aa009c01280030de215cc5c08bd315420da426a986b1631012600180251a6e18bc24e8945210e193c0108747004e45540298bf1157232ac024823702c9014e2b3813915c6193c00e8ac70e7201245a14021804244ecaf280030ae612743178025071211748aa833d0de21d1c1d282a51efa014a010d15507120cf40a481152bca60dc01280030de202d401081a3002e152c20e913b18ee4c6c3299737046e3252010c389067a052408a9837004a000c62583510aaa008489d8cac816b2fa45ec8555004202d45fb82ad180502ee2a480b480431bc42b697cf10ae217c8ab8853118a1d2c010919d24ca192c382932c816b1b6c378856b01f612f442282d118ce0ccc18a88572d4d02be2a48082814b058c28840838dba1bc438c856b097a284c020874280c312ec2db40418d5e1ac405a4009844e0b4c2c986dd0de21c6478694c5112e14948ff40038006002403080412ef248dc012823901065b8c609408380065de491b804104720184004802501065b8c1078cda8107020c0019779246e010411c838f00c219b40048435004a158406c849d0aaa0da486c96df21b9020e0019779246e010411c802500c20024b7188fa80c30104bbc8009246e0094a05806118420e3c0414095a442332a041cbc700062b9c1b4822705a632840b78cfb14a215841b288811116466c3f4880306b21f64b2e830080c35de401280412816002491b876700060e3cbde823900c2020c6098cdb1772089c1698369001a205c0678157244232f2041c083176206dc604406191f6020c5674041aef200241c4983700c233ec6508371067a03242aa804080c360dc1c49779001248dc012800300c2083c28e8095093a029420e871b0c5e2fbc55b8c93044e12a432580ba80c300240128003306e0e240309779015e324c1a886d90bae15843a2860d0176326c64b88a710ea5a3c8b98c7c81770cf452280c8815f002424e80030c5e60dc1c480612ef20094b71894503ea33d43a2833d01921c142e340a5993607dc6714095893a18bc2ca85d10c9a251464b8bef156e0d44452871d044e1e8a020c1150382045a01ec8fb06d22e4201bcbe917260da45584009a46e00dc0048b7307261d8c001838f170605dc5ea4009806e316c01b803d00121c740128003071e6104af2934b0ac61af464988fb19f62ee425e854906d2080486e8cf52c5a1442004c38f0012336a01ec037246e304a01bd237006e5de45ef803d3082308201ed237007a302433695e5008100f691b855d2f7a308401e917317f900f601286f5246e60fc5bd855d0b7e24c40e583b902ea2a6a01bc02500060e3c8aa9779006e6104af2934b02de020c2eb8bb1159e0da40e583f50b7e24d437983332d8e029201bd1552ef2314401b8c69306e00f201bd1552ef2314400b838f015e44ec08282ec806b0d7c59d4025806a5cbc01a80250ec606f201ac0250ece074c3b194210176035c01a803700060e3c1cc8acb168e18c404a8c4d093a61ac657856d0df2306402988e111be0a9444283a529620cf42e480ad28de0b4c66f80f906a1025601a80bb01ae00dc1cc8b4700062b2c1c78a03140e00943b185632bca4d2c17680ad19ae48fcba994f9299e337a01ac0d7017648dc04a803517b615cc1cc986b164100d6012838f0ec6158c9a5803505d90256012876703a6035c32780bb0ec65084317849d083a152c1109201110a5fdca5898170416044404a8279048a534a088c54b083a0884317864f274a296464786a912f9035e012876703a61d8c67680d718da32940888cfe8237055c910411199da152c20e849d239e055403f40bb804a1d8ca1092370ece074c05d8c2519da000c57580d718da127465281110a960cb46674111883a089c31881111a16165432695db1c8e228c0ab9817303235ca088d3d1245217240f087eb247e2d9a06bc0250ec657940418cfe817748dc012876703a6035c0888037189a000c1c795e5159602ec0568cd706d22a8cb6a8d350391044600180250ece074c2b58c8b11c2221494381ad10e2193c08d84bd0a9214ac2fc81590cea19cc24c811117b6579424a4111804a1c0c0ab8549035a12f43b381d30ad6322c46e880f10be044405694af0dd22a942b18645242e0ee426c4111804a1d9c0e995e5154a15cc1539819022105660e1802502361d9c0e98763071e05645ed81bf0ac6138c1764159804a1d9c0e9864f0a9215ac0d68871097a14ac2fc8c8b11c2221433b84a50c0a1c0c0ab88dd101e237c42f877902b216340e882d3295e260437c9221157d074605685912bca13743728c568387009408d8549035a1d9c0e9856b0ef219c42c541bf8b922fe49e8822e8237) (q (ReplayFast.packedGroup 6 0x106c2b388850a86492a08ec23b006a5444667923717f23bac59d82e919724aa446988cb250e455c08e8cc124de159c0f6411d804e51bcc3680ac806b2afca888035053a099408e429da46e2fe4a888ccf04760ba465c863308760a7459d42e9a46e2fe411d836b06da0ba208ed23717f208ec55f80350716047405642e9806a02b215bc2290732195c25f4035957e0ba401a4043838247b201ac1d318f208ec316838505e2522c4699201056e010c24c8cb905e607c418781c12baa0ee4b1e8caf2a2200d2021c23b0c5a31e4a4588d324020bec65c804303e20bce1e291ed08920704b7d404381824924187804303820bca17dc23b093a07c432480c1061e5c0c0e08cb905e70ee4aea42b78476074c3168c792916234c44282f10dc20a9415b8b3b0ca247ec33b98170b9212640f8864901824d9465c9703195e5e84a8580352dd23302174cabf05e60ba463c42f3957e0bc463c82c70c860e1411d8cb9072a0bcc06085c903e21a648f681c12bdd0bce1ca892b018207c2174ccb9070a1264178823b05d2234c90082f3095607c2179c3c523da11240e0968885e308ec2ab8c78806b333c2b588cb22ae49bc6609237046e00d45fc42e984765e2c63c42e7a4321ddc09a40df81be0eaa15cc2b9226d05be30a86130c2251bc186846c813354445ef816f17b61bc436b82e705d20bcc04c93270c760e2c54542e786ce0266174951117be05bc1738bd917b61bc4179874b11ba1ddc46f88750dae0bc4391870f06660e9c0b583a501320b1c166868115160284af893a285f353fc04c83a502d61c8cbb781a90cba00ac63297f904fe034c50d835a85e754445ef856705e615b40f842f3a2be0bc65e9951117be15ac5e98017097a05bc2a8951117be4d445ed42e9aa222f7c32b86530bca008a173c0172a222f7c0b782e711d607c2173c16f0dc254445ef857f15c6007437b82e72ebe2f4a173c56b0a9a27820d2c65d0a3658140d28cc680bb2ff40fa805d05d2302202ec2f117be12f40fa85510dae5f34468885b09ba0454465924511a622148a4801d0c5a19b418b82e700fe48fc33a96c100ba055c2f442f183ea15448a4801d07a64da2174d76717be156c8a48a9285cf1944326801d07e65762161c2c3058e2722171c3f10a15054e20b815300e905862bf868681e71a0434480f28007000c0b040db8006036a047c003011d03ae00180ea85c3000c7cf42df8006173a16ec0030c350b6e001871482bf000c0af41cf8006073a16cc00319e50b5e0018a2885ab000c84a42bb80063e1a15cc0031e710abe0018f968557000c76342a1800617aa14fc00324e10a660019226852b000c2ef428780065fc2142c0032c650a0e001924084fb000ca444279800650a2139c003198509c600192c284df000c95f426d80062562135c00312b90996001876884c7000c533425f8006340212cc00314c5095e0018b4884a3000c5ad424780062bf2122c0031679090e0018cfc847f000c574423d800631aa11dc003199908ce0018c22845f000c5fd422d80062de2115c0031319088e00189888443000c67542158006301a107c0031961082e0018ce0840f000c5e242018006329a0ffc003166107f60018b6483f7000c68a41f7800633420fac003184d07ce0018d0c83d7000c66441e9800633e20f3c00316c107960018c6e83c7000c68941df80062bb20ebc003183d07460018cee839b000c67341c9800634120e1c003179906fe0018ba2837b000c5d741b780062a1a0d6c003177d05fe001856482fb000c59141778006313a0bac003171105be0018bdc82db000c630415b800629da0acc003158105560018a988293000c572413b80062d4a08bc003182104460018ca2821f000c648410b8006327a082c003193103660018c7a81af000c5cb40cf80062ad2064c00317d902fe00182ba816b0b4c38b88df11ba22c43bb85f680e71bc40d1406780e6019a057c54906c5026e431834f2432237c450860125050136028804d09e101de11287e70872094a030c71d0b2a1bdc49c85b7116205fa029cc1911c61be42b5854080931c648ab93790f0d01062b4809a807b416c17b8f8a806f23843189494805300bc014810f00ed009e19e82d90e0a5a4a012c2d30dba22c2010c22702b5004600181cc801b03a40708ef2801305f40b64003a46e0e3c0208049004200240068b750006009451e88df10ea008437894e716e100360048041000601242b58025001a260c4bf8be902763032006c0090042009c00180490ad6009432780af00a5002601280030de201240d18021004e01042b58011001a042c0048037017e2e4201bca3d11ba203c46f88e10c9e1bc438c82d309aa22c401b8a6d30d637f201bc2270a520d62004c02100920104013802500061bc40d18011021600343a38b931562323426a8b2d0012005c99485630d7e0bb428691eb0766078419993151929002637884d5165a18dc169841d261e002463b8653247e3252008c027000615ac0128037147a2384943864f021600f416e85d7130e50c400885a68083000c024856b0042009437887470ece49a4bc1803f0daa151c02083a70666009cc208d4f108a005c20e806117ca2a3401186350f2d018638c803d0c6a0184536865722ba0df2030c3690f2e2bca024c04922aa0d42029c02500061bc492a88e1250e) (ReplayFast.packedGroup 6 0x115446987e7011e02a40558aeb15862a2437a82d3028215e456740ab86ce024400582c7009e0e1c16e8455011e234443a801b0ace02ac0568ba52d1e5434bcf823881570d9c152809100160b1c15f804f070e0b7422a88d30fce02a4047801b05a6030c67f8cbd0dea05042bc8cda81532a6c5bd8c132c5e00b2047c57f0035013e048800b00360e8404784e3009e1444756408f8afe07da037c7071bfd013e2bc809103f61bd41bd81f5070e070c16986dd03a2130c98780fd03ca1724bf5400b8122006c2b383a1073a0a94005815901be013c0fd857f0af207dc0e8806f014a40aa037c37b03ea0e1c0e182d309861bd41c581df06ce089c17d86dd04b2098c037808f094a128c9c481191efe3eba047c67701521524100406f8dea0b4c11388a7114a0d3c40787e324ba0d645ac9650809f0e2c0058159003602441b3857f0af2013c5758acf15861b5c2a6806f2715013e00d85790afe0244005815901be159c1d0839d054a0d9c047803519da01dc1bd83870a9a0b9c0278c1501aa309416e80ad10f21fa4113824f2ca2163c0e380ab2b4e404c19d8f2a811f006c2bc857f001605640488567054a0d9c22986d7271623441a78875011e09a437a818702820dec604426986f62ff20c3c6ad0d665a3c275837b0b920f64b62801c811f0d9c048800b02b21b5c9c588d5003615e42bf8567054a0e1c04786ad05a62e945d8854d08e1023e36b857f06ce4e2c2bc8187018632f40478cda830f1b5c5d281871761056600d809106ce074c0f186d707162b9c1ef857f0af2332c674808f8a9a01ba005c01b001615fc00d838b0122074c04785790dae1bc42b3836706f6073c9f788cb22ae49bc3a58b570cae08dc16d93a11689023e1c5801b0ace07ac0a4837b070e075c10382d31ed21b7415d80378af208dc0e6805b0391002e00d83a1073a0d9c1c5837b070e05642bf864f0ace002c31695cb04e5002e2b382a504d200dc005823f02aa06dc2e884d5011e056a005c567001608bc2bc821500a60322005c2a50c9e09a43a588e1110a605c3f382272ca2569c00580d50a223d3a0acc567054a0d9c2e4857f04fa00de01b921111c2237c442887509a618c40ac8feb036d00de11f8037006909f6327862d1b1209ce05683c1006909a635686f904e608bc0dc829884b703e408540f78b264b043f486b481871b7c06140df8c5a18c41c581de8187072c127409187424eda00dc01b01ee144200dc01b034e0e84061401b81ee0e8400d80910187061434340918122061477e401b825e096c07b83a1073a006c06f80c30015006e00d81a884b70e8404682198cba12bc1bb80068037035400d40f781ee05360c2918881ef0e84343838b029a3bf49c280f7059e0ebc39c414d87420b2c0a681a702620ebcb0282ee829b0e740a682bf05962b8c434414d87420614343814d2a8e3bf210bc159151e0dac53e4213845e05641b481be842315ac94041f986da41120aec29b075500de3278037183104d638c856d01f2143a095c7190df24c4460c409789760d42031ca97051a02b2027c87311ae04d2022c01728fa2e1201dc21328f9004e2ab854d06a100468158143225603a40d787bd0f2a00440098f4f0076585c7f2403b83063e6a009c0111f36004c0c18fe4802700448158143225603a40d787bf0f423acc7cd80070bc2253c03182eb2182417410c825b0026118415a4013a86a09a415a4011a056050c89580e9035e1efc8c587bd0f6e045477c8011086a004c7f280ff0bc205741b4957080273e6c1578006802340ac8958f8d02863be47428f4f01d206bc3df918b000e14240cf8fe4801754441328e7d15a2145c1d380110422002c71f8a5301ee001c7cd90c10af205fc21a8387031606148099505103e3f947c68def00263c5a008d51104ca0e9c73e8ad10a2e0c9c00880071f3615e40ce81a102fe3f9421a818b031a025c40f901322223d3a008c3272a2209941d38e7d15a2145caf5947b01ee07bc21a82cf03f2085c008947900762abc0228ef90316061440f81a908ee013c09598132055011623d84752a12404c095818b1f920462008d51104ca0e9c343847b0af2067415c8045070e471c6b1827d039e00442e8807685f71b7419a81c725490bce04d942685d3155c370817109b90a763519390851b0d4c46e836b283a49fc8b742538d5e1aac911423ba2c600d203bd511047648dc14e87190ca20a9c33682e9015a0bc41798253051a0e64a578607102601dc3f795a728090a3691b823317d60a344758034851b0a9c3289237046645c446988cb22ae1fbc17882f304a61c6411281bb02721c1c00e859524de01dc2b395a730d25f7c146813703c25a6a179c2f10fc21f9c15b88d322e208ca178c36f06d208ca174c265270d0a76a88823b054e07ec91b8c2505d20a7412e42e9aa2207ec11d80ad2c4633fa14ec2050382093a11dd511047648dc011423baa222d9c0fe864f06da089c14e88d30fce18c417480ad0dc6003c0ab88f1006a04e411d81a685d30cf41c3919304b90a760fe9171015a5b34597940f005908eea888b670c9e07f491b802d06da15fc2bc8035168e1be44604145870e02b201ac23b246e2fe4a888ccf006a3bac59d8237198232e4a888ccf0dee48dc5fc8035047604740e9864f1dd62cec31d82e9255232ecbd0814511a6)))) (q (q (ReplayFast.packedGroup 6 0x3e7201fc01900462f1c1b594368047008c00c85570dc20dc408a8cfb27f24c94bc54023a276332a00dc01900365d240114037846e2ce200dca9506d60db4541401983a648dc0eb801b039a006408595a900e6078a00dd75f003307aca8881e30df200640f0803703ce15b402881cd02e6075c45c82a5007e081c1aa801b05a901460f5851d2a22078c2b6803703ce195c37c81d3142601444714019803207ac2b681eb0df200dc0f380572d9a0cf40eb810b06fa12ec46f834f0155015e1038057006e079c0f5805b246e075a02dc6f90e320df4169825b11bd015e0f586f9006e079c0e487052ef6081c91b81d706fa237c0f48a0f0976042a028c1cf08e100de01b803fa70e54441324037a46e075c10382d32a22078c01f8237039203540f5805b006e460c0e6403f840e1ba40854019aa22078a008c26504950036a88803f00220034288800b0956438c347900b00a2435a008c00d002200fc2888019246e002c2af82c700ae1a3c02f80511bbe01a416f829f04220d72034c011001a0a5c170865d00d1017e163800d0022157c91b8019007e144425582e10cba151c748829700be01a6034825c80bf0b7c14f80a906ba15ac7374057874e4e1c19982df053e02a4422835c80a30034008858701d2144425582e10cba190492c83a300a221043e381af028e28c440f90bf03420624516849080a312ac21a866d094e2994a85881c807f003400882cb059a00fa00cc00d0022151c2af923709565444170800b086a0b1c15f82cb059a19b401f8511003209e402f856700de01441ec98210342029c044811d00ae023610a825705be13540de40578136497402b850101d20fec63a8280811307ec10081d104b20a7ca0680410dea402c4f790d680df09e4138806f03ea07ec10081d10db61bd499a88632432216429597cf0c0a045445781dd05a6070a037c11d09d60d3c46f809b042a030c12b405f8956544432082c7057e10ac95d809d284a001c1ec827f01a60e8c50d829f05be0bcc054403f8956157c32087070afe0fb491080b308561014048401983ee047410780d9006a068c117401180160044b0482ec8023003400897d7059a006404681310536076a00cc2bf05960fac00c83a300dd006625981511f35004600697d70022190416382bf05960b3401983cf084a0904046805f05da04c4383829b0d8245344034011801a0decb0480b105d9003691b803f00160b1c166800d003202244e4818f02fe14d4391857501e6144487180111f19022600c800d007e002c16382cd013e15d40bf828302aa065407e86810111027e0ad8019801a002c16381a9286a06541ad80f702fd003601f800d0e8e002c16382cd013e05ac0b3817f01be27c40aa83a30032160c89d828a80331d1c06f82bf0596067c0ce80190e0e47ac43482930da20b8a044c0190d12028201fc03f095e023201fc00b0d2653fc1668089058605fc391815901d50036006803f0ace05e400582c702d606a4a1a835b01ef0cf417c40eb874e086414d403f801a159c0059843007e037e0bf82ec807f002c163817f030627c434997df0b0644ecb30400d807e138c94280df0d261a0434480eb02fe002c16389f105ae0b3400680fd0032420c07b819501433a8c05040f7858e05a40ce80a7053d003600582c713e20b3404e902d0b060284006812d003206540cd8fc481d7037c1d1800b2e6615d417c40df8016060c07580df01ee0b245e140eb81d6060c8b9800b074e4a14163800721c614dc864815281d7060c264872300160e9c1668109030e03ac14d84070231061e16582a28307002c1d382cd02fe0b0c257815481fb002c16380fc82ab002c16389f11f363bf400c80fda86a03f201fc03f001614440aa82ed02fe060c1d1857902f20be20c1c00b0a220554176817f058e0b341d3815b043205e40d9829e82b7002c288815505da15e40bf415980160b2c151810901d5055600582cd0eca610c1d3857702fe3e6c25782c282a70cf414f403f801600fc349876505da14440bf85792849047637886f902390526374811082774ac44f28c7c8233141c190850481fb067c0ca40f7809653fa06fc2cb059a054c34783a681871be42b6837c8153030c054402395f2008a061c2f1015902a615580ac8123060cb81817e811f0e9c00583aa80d30ac48454063828e409a017c2e5005e1c1c571832a809f19b4132404783de0fbc1f48047134d006e1c58148801701a4047837b009e002c15f801b0ace0d9c03181fd070e0f540564063857e0b1c2b3809114ea0e1c1cc806281230afc1528eeb070e02b40618b5080d30e1c02786f1011e0dec00582bf058e024400d8567073a0a941b380690152089c06f828705a615fc36e86f10e320afc15282450af204ec12b84c301ed037e37884d506be06e41cc88df0d660b44463834f23d607840df80abade60c9a054c1b707ae056a034c6f1015202ac26a980d00d102ae36b857f14de4e842bc8a7081531b5c2b383df1196455c8cd941d0afe3bac36b85790152030c57b93a10f4d02a659b93a11681023e1bd804f0016006c1b383870afe0afc01686570ace12343a588e10fce023c15f802d0cae159c246874b11ba1ddc16386c5286e0f7c546408f857e00b416382a502aa08b411292c1022d013e1bd804f00160afc163809100360a941b3838705ba) (q (ReplayFast.packedGroup 6 0x544463e406baa22326a033c0e1237e1efc8c5827502fd01368ec8008805705ac2bc802a808b084c10b836f06da2db200cc28502f2043a00ad511003207dc00a800902d65ed42bc820110fe06a406680d301c603d402681f2802b0054004401980325444033804f0089019ea888009026607cc100804d816e07ea022c17f02c10066a88851102c6013c02280192a0203ca00cc009093a013c16b912d003205fa022d5110a22058c02783a6802b074405782008013002400a951103c9005e0b58579046e0ed200ad511001200540228387002e0b5c370947d11a2216c89d81f127f204540ee4045a46e026400a800917161b8c169804d07162aa40fc815700ce01140048015246e2e2c04c95cd009a0e2c554806705a61b8c0fc81572ede31440a086fb046e318a033c00907162aa40058b25054e013c062404da46e02640048b8b06d6000c00ac015246e026200ac009001a005416997ef17150056004801500aa2e2a022d81903e100560048c6d06d60bac0068015155238cc199838b001a002462d8113255202f4468829b10ea04b4b6e4015801231b4371836b13721c5c113863b07be07e446988d10fce1ffc62d81cb055200542ab84bd01a10056180825500d603fc0498628801348dc00a986b0132011400a8139073200242b3856b034e05ac58c40098012026402283990e8e0154578836b002a013446e926f03762c72026c777286e005a00ac1f10df200243a3809900aa1b1400b85570976247c2b6804d02e21374169801480ab0cf49c38387009e01c2026c6e10df212ec2b6801a808b0134004809900ce0a3405693e711ba1ddc378893f1286005c0228054809b013489d81f080ab015409f8c1a80cf159c02681f1013200242b58ae300ce48ac46e83532ebe44ec5c04067aebe3122026c56d0df20264004874f051a237c46e88e310b60d3c3bb8779002e1b8425d804d286e23ac2ab92c526b64fe41b393dd027e04540e2400980ce61ac0bb88dd101e48dc04c817d073200240ba821b02ae4884033c17711be019c0048175017608f491b809905a607c40c7817d0732005c09a815302d9063e11e86f1001205d436e817711be21d438585c9246e0264169871928de05b407c801682ef019c05d800d246e02641af926f02fa05b48d38118817748dc04c800902ea1d1c327823d009e1bc436e80bb06ce13540be808f066605dc38680678ada019c0f841778b921744a37816c817700240ba823d0dba1bc43a3804f017607c4033925511be21d41d3833328625ac42e493d102d9019e2b5806681771bc460c88df10ea08d438740098e8e1c6491b838706e2026400b823d0de202ec36d8177055a07c4288856d097600240c7804f000648447568fe50696237a0c7c387067a01c600683a480cf5d7c0bb4063801a01c4033820900c64be20c4c0350ada2f5a034c00d00d1028e05182fe830f06440c982670499060e1b68ab282f71b1439741798dae0c4a0b9c6c50e55057e04c855502bd05be03b823e82d3172402f41678dc251f499293f882b7013c03740118432004208ec11d00210036006801082b305bc0084155834a0042022c66d0089000e3368002805700ac0084153af3e00420a8c821002104f6336824a82771ecc008413188fe0042096c463002104660f68010821b04340084113843a0042085c2bd0021042633682d48203120400840fda06e004207bcfa1002103ce336958c81d710ac00840c3ae2a004205ac1d9002102c6b828010815751a400840a7abea0042050d2b70021027e32f80108137197400840958c860042048c64100210226258801080e712bc008406f89560042036c69b002101a634c801080bf1a74008405b80ee29d202bc6e3016901461c5806c80531c8c014403f8a7204f201bc5690a81008e2a48522803320fc2884011802256a401b4011806e00446508019246e2fa200cc0110032008c1b5913b1725008e011856b0022006417388dd30d60d7c5964037aa2200446508011004600642a6831c804f0e2c1d3402380465d7c0088350804700441a880232a22099428882608047004463b856d2a223282008d511002100569fa8101270216441a780e92969004600c85570dc2005400884bb0ada247c37c82e9267205ec962834f01d203c4276401b82f61c5c02488b111960a72008c0232ebe008c89d92370022006400a86e1004e0dac5d584bd0ad6224c0cb88dd16ae0d7c00d40278046006400a86e1180612f40cb81bb16ad008e0088019002a1b840118c1d195a12f4449819711ba2d5c0138b9f06d648dc5fb4027a46e009c5fb835f1671008e008801900462e7c1b5817317ed008e0088367067a09941d3401180465d7c0118003071600440b5976f05b5008e0018015003250dc46591570aae00dc60e8cad06f6008a01bc015003250dc4659245007e0adc01b986b168900de09c8015006e006201fc139246e0064a1b88cb248a300c01bc56b07a25b02011d26f0ea62fdc5ab8399006d00560898023178e00641b580150716000a00ac023178e0b4c00c86e115ce07e40ab809500321b840118bc705a62b9c0fc8157007e234438b80f916ae00542bc842d2f6a080c0d4887f01a6033407a82c4802b0064370803f11a2216c2ab935d27f2138c113863b11aa1de446987e700462f1c1b5801519d24d5c962858f0276) (ReplayFast.packedGroup 6 0x106001800d02b900ee001802a8063000c832942500de05fa014c499014d009609f8193004a044c09a803116be0022012c003004a04d401881c9085a026c0048705026604b425d86f5032602fc998914b0b72159c42b85c9033e00a442980c307b213bc05c8477024e60a201cc0030abe5d9c0558181038500c68b28025804a04b489d80da804b009436d8134804b138c28880f30a9212f40cd8031001205fc9758e9f10da216c1a781350dea48dc2188025022900c600180f30a920244018806f0136485c1dc935d10be231409a96d900d100c6018838701c600c40c6818b06ce03cc2a484bd033648dc1c58115026a043c16986f5008200e440f8037102a1f2c9b08d3b00ce376a01cc003001a0ccc1a0833f073e1c4408581688063000c0798549001a0e9409a833300825a6200cc0d50afe00640d5401f82d6159c0d480d5171a2c9c19b8be08033594c07740018b16151c0004015835e1f0c76295bf00f9001e28e8279097a0362001c0150c9e001c027923700061bc400f808f066600e46be88450062230c1c591f5110a042415298170012459400c40398006013c91b801f000e0054047833300aa031c064839903fe5dc41a8856b286217242e8946f020900c60279237003e001c00a8003011e0ccc02a86f11afa211445d91571832009c046816b22c608bc1cc8244804f5dc4c35820e803f000c02780150c9e015404780c706662682001c04f246e001c119800303fa08a400a839902de0e2c03b811102120a9400f800922ca00c40608221010a3bbc38188e10fde5174147401f800e000c0b7838b0212013c91b8233002a07f41cc80270222127484387dd21ea00d4110804b2e79000e0038111002a000c004908700a1000e0279237000e08cc8fa823f044e18c413b8111002a015405680a905a61ba400180a5003e088425e805300c20a8200fc04f002a5d9c334803509723ab40954019842a0e6412b4015800e00640719237022a0b4c38e8015026a064c2eb81930b2604fc06d941f2ece04b200cc007026a44ec12e812d03821bd42df819280171bd49aa40078072013c1d4804f011e0ccc00f82a50a2200e400c800b0de2193c02786d70c5a00042a3866513c2234c2b3888523be001a01cc019009e002c04783330dae0d9c81988d110ea250200fc00b009e006400f83a7007222f445d877722ae199490885470ace3bf41d4804b0d0d00e600580190dae250200fc00b0032193c027862d06ce058cae58567029a1a1a005c04f003e002cbd28019003e0d9c81988d110ea48dc36b96630072017404940398032007c1b3903311a221d436b96b12cc60294027800b018a0e2c01c81c700e248fc035403980320d9c81988d110ea1b5cb5888d50ef21ffc42d804f001603142ab8d7d0e2644dc81586ab0ce206140c680e709ba162c7f28ef900fe1784a24824912b5007e027923700321b5c3168003074e007c19980392916155c8a488d110ea598c389805d0b92175c1b5819d27a205da01cc13d01320dac0494019803202b400fc04f270d006600c801f006a00e40b084c3038a48dc0b682d30e2e18b4a4888d12d0e05041b580030716038411b80768073013c0b5801f006a006491b816d0c5a1c5c05785112916155c81591371fca234c46881670abe480444280ff028615e400484a101e216446f780071f860b4c07c8f4f011e0c7c0a084770609007ec358019246e05b403b80e10716000c1b5913b0159006600f816b04760064004855902f2274200fc01900121564027817f003e00e4aa391368033010c00c97670cd2157c01a84b903861be460c805702890066021862d002600642b581890f061cac4659157010a0e64c358b468033004c02180190f060d444e889e1007600d43c78399247e2d1a00cc0431dbe055c02d807927262cbc1af88dd0eee0064be640798086193c559818300ee1454c0c964c80b7055c02188eb063200d41cc834900060e2cc0c805a8087010c91b8a9700ee2fac4758051b0d600d2021c86b00f22fac028800904ba010c607405180a221ac03c848b22ca3014985913b006901e6028886b0d8a274401a807900124594602856b02363b7a03cc051009e18b40b988d3110a0e2c3279817054a0ea2028c0310ab20022018c0c100f6151c043808b00a20b04018812500f100c632480c107163754018846a80f703041c5854700f606540cc800d00a2053c0e7407b818201ec028c1cb0a8e0a0c1c880c10c9208c40e6812302420144144830b03aa042c0e7c04f074d073606080788397151c1c8917303850156a888054831354440c441c9aa220b5a0e3d5110ec1056ea88815a800754440014109aa220422027d511009d037ea8880de80bb544402e4165aa2205920dad5110369036ea8880da838b544410241c3aa220bb2000d511000106eea888f04837354446c541b7aa222ae20d9d51104710696a88829e833f544414a419daa2233d20cdd51104dd065ea888a5e8327544412f418faa2227620bed51117f905dea888ba482eb54444f94171aa2233fa0b6d51118490586a888cec82835444685413faa22080209ad51103f504b6a8881f6822b54440fa4113aa2207ca087d51103bd03cea8881d081c754440e140e1aa222baa05ed511158502eea888cbc816f54445dc40afaa22329204cd5111731024ea888bee80e3))) (q (ReplayFast.packedGroup 6 0x237c43a81530e1600742e4859526aa03dc0af4009800600440078007000a004c00c8025023a002c288800d05a6002412284bb0b6e012412888bb0e161c3c2e4833301860e9471995052ec615e40c580328013000c008800f000a004c00c8025023a1c6400583992f3a0df432b822906ce237c47189a10386216c3bc82f50a8e157c2c5807d09ba002421b843f04a500460018007000a004c00c8025023a1c640058511246e0444119803503fa0b4c25d837d07ae0c4402488df06ce21dc1a788b100024e040768dda801f000c003800500260064012811d001648dc008808d001e005c07d801505a608ca00bc025019207fc1aa80ce802b000c00c811d246e068c2a4802d0cae020a007c00300320014012811d246e0052003c003000a004c00c8025023a48dc00780090036001c0de8015815a08b40d180d6800f00140098017002a000c00b80050026003c004801b0032009408e9237003e085411782230456001c2a480370046016446289ee803f000c00b80050026003c004801b0032009408e800b05a6068c10784bb0b6e012410588bb262651ba00dc003007202d200bc003000a004c00780090032009408e9237022208cc16980fb22ca0882009c0c7029202b2007c00300320014012811d246e003c056822d01ae068c00b81bc801f003c0098015a46e0324169801901b2005425c97b504f100560018019004a0474005800d0b6e012408288bb01c9004e001800f086a027c00c8025023a1c6400592370aaa005411784bb00261ac49aa88df24de00743829331022d00560018019004a047416981a30026005c107401380060064012811d001612ec2db80491102215c43b88bb27f21c3c09d82f702b20b62007c0030032009408e8719246e0444119803509760b4c2908242800b001400780118716006402580de801f000c0158005800a156400491650025001636292370032001496f817b00120d9c1ae8045034a070c8d7855f05bd001600588d50ef2162c2c688d110ea0d3c3ff86c50e2e48dc00c8005034a003c00886ab0d5a005437a807102ee02f406880ba802b23443ff834f10ea002c46a87790b1a162c00286c5001e004435686ab01d2216c4699287003202b401a80af032e0384081935d07fe05c400a8383023d004607486c50016006400880ad006a02bc07093811a660082008c0e9001600641ab870f11ee083420181af0f82201419c8a35271251c40ba9335031d003e00588d50ef216342c580e911a20d3c42d9237003205b4049817d0dea4fe40789380800b000c4659157001648dc00c811d24de1d2c32b80050bca00b2002c0030016006408e88cb22ae1d2c32b85fd0bea180c3a788d50ef216342c580e92336234443a87ff0d8a1444006801102d6003c0a381af0f7a1e5406580050036113c1a684fb1f9d001600180e9028e06bc3e187f70f7a1edc0068333074a0d9c0b5851d0932002c00c851109721acc9ac8359001234cca3380050936007c031806503423c82007c003003204743629237128202b401a80a905a6003c22784bb01450046001800b0032047446591570e9617f42fa88d110ea1b140088333128202b401a844f2616025a008c0030016006408e88cb22ae1d2c32b860311aa1de42c6858b01d2466c288800d074a0d9c0088a31035e1ef43e187ab0fee007c09481b1020e0d6200fc003001a3e947d5820905650046001800b11aa1de42c584991196455c9378019023a1d2c00683a506ce02fc32b85fd0bea180c2c680e9233623441a78511024e471c40f81af0f7a1e543eb80cb003e0c94191802709721acc10f835902ae0042013c00300320474362800b267a13b42278b9a803f000c00580190a22003400f81a11e42504c78c401f8006003485f90a5041200f2008c003001a02740d087f88017159c02a801123b205ac0d4800b06b600eca1a400b80aa007c0128567008600448ec816b034e471c09781a9071650d40c8923700aa0094004804d11a2216c38b8019038a5ed421680cd01a612e401f80f5036606ec26c83c5016e05c400580ba8023000c008923700aa007c0128567008600640e28511037206d41b582d300620e2c1cf804102ae069c0d4812f1efe033406980270b0642f4505806f030d009e0018019001a06340bf80b1026203ac07b814b008d007e00180190022015400f8095071600ec01780de803f48dc02a856d0ace006402280270086007a013c003246e01542b5856d0032047401381bf045e1354122401fa46e01542b5856d0032013c1a88aab0c76007a027c003246e01542b68019008a159c08c80190ada00d49f788d110b601542b3805123b2002402797b480a3000c91b8055003204740dc81b509aa0592027c019006a48dc25c894717e62e746e98b36809b1b1496e404b80060e2c04a802f0021010600c81b503f206da01ec003001a409c85290f91f1641f4073913f04f6243a019c03d217d00be0ad8003001a03044d8810c8033000c09c8707001a15fc00c802f30d2527c09b8033232e02cc03a83e700e60554a6a40118006004400683ab0096000c0068011009a010404080cd304604040a8818d08123e6a008c003009a00340508009013603f4039801100be3e6c0368411081606140c688f91fca37240d08fc31a663422026c003001a0ea2025c0890535010e2ac804d0025) (q (ReplayFast.packedGroup 2 0xdf432b84c11342237c106834f02a64cd444a81ad07fa16d4ac288b901ba0a42000c003000e00140098019004a04740058511246e00340088009019207fc00b837d0716237c47188750ef21c2c00085c9013600a2004c0030022001c00280130032009408e8719001648dc0068009045e00b425d86570e96) (ReplayFast.packedGroup 1 0x154001800b246e00640028025023a004c0038001015a06fc116826d04d6035c12384bb0732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37004 : (runProg 6 (evenMask 217) (s37004,get4 s37004 0) p37004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h48 h64 h78 h79 h91 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R (R Z7429 u44 44) u80 80),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z4636,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5561,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z6382 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3775,(R (R Z7626 u44 44) u64 64),(R u68 Z168 68)⟩,⟨Z1138,(R Z5082 u114 114),Z1138,Z1138⟩,⟨(R u103 Z2016 103),(R Z5763 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2894,Z6618,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z395 1),(R Z4178 u124 124),(R (R Z7795 u64 64) u95 95),(R u1 Z395 1)⟩,⟨Z1313,Z5223,Z1313,Z1313⟩,⟨Z2228,(R Z5862 u114 114),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6896 u44 44),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4406,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),Z5355,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6162,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3353,Z7135,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3603,(R (R Z7474 u44 44) u80 80),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4684 u114 114) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z5583,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z6453,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7677 u64 64),(R u65 Z207 65)⟩,⟨(R Z1180 u95 95),Z5130,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2046,(R Z5785 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R Z6674 u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4218,(R Z7829 u64 64),(R u78 Z472 78)⟩,⟨(R u91 Z1377 91),(R Z5255 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2300,(R Z5970 u80 80),Z2300,Z2300⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6977 u44 44),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4494,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1647 96),(R Z5387 u124 124),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2573,Z6226,Z2573,Z2573⟩,⟨Z3413,Z7211,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z7520,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z4709 u124 124),Z1070,Z1070⟩,⟨Z1937,(R Z5677 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R Z6514 u44 44),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3861,(R (R Z7726 u44 44) u64 64),(R u78 Z274 78)⟩,⟨(R u96 Z1219 96),Z5163,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2093 57),(R Z5808 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),(R Z6708 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4266,(R Z7851 u64 64),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5286 u114 114),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2345,Z6018,Z2345,Z2345⟩,⟨Z3207,(R Z7021 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z864,(R (R Z4566 u106 106) u114 114),Z864,Z864⟩,⟨Z1724,Z5411,Z1724,Z1724⟩,⟨Z2661,(R Z6298 u80 80),Z2661,Z2661⟩,⟨Z3471,(R Z7284 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3716,(R Z7563 u64 64),(R u4 Z149 4)⟩,⟨Z1115,(R Z4728 u124 124),Z1115,Z1115⟩,⟨Z1970,Z5700,Z1970,Z1970⟩,⟨(R u117 Z2843 117),Z6557,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3884,(R Z7761 u44 44),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5186,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2162 u44 44),Z5830,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2952 57),Z6798,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4310,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1497 u95 95),Z5308,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u78 Z2384 78),(R Z6110 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3292,(R Z7071 u80 80),Z3292,Z3292⟩⟩,⟨⟨Z917,(R Z4598 u114 114),Z917,Z917⟩,⟨(R Z1790 u39 39),(R Z5542 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2689,(R Z6334 u80 80),Z2689,Z2689⟩,⟨Z3527,(R Z7388 u44 44),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3586,(R (R Z7439 u44 44) u80 80),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R Z4640 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5565,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3782,(R Z7642 u64 64),(R u68 Z172 68)⟩,⟨Z1148,Z5087,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z5767 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2900,Z6638,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R Z7808 u44 44),(R u65 Z415 65)⟩,⟨Z1327,(R Z5229 u114 114),Z1327,Z1327⟩,⟨Z2238,(R Z5866 u124 124),Z2238,Z2238⟩,⟨Z3061,(R Z6916 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z696 78),Z4413,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1539 96),Z5361,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u48 Z2469 48),(R Z6176 u80 80),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3372,(R Z7163 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7481 u44 44) u80 80),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z4689 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R Z5663 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6470,Z2753,Z2753⟩⟩,⟨⟨Z225,Z3829,Z7682,Z225⟩,⟨Z1195,Z5137,Z1195,Z1195⟩,⟨(R u103 Z2057 103),(R Z5790 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2920 57),(R Z6680 u44 44),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4230 u114 114),(R Z7835 u44 44),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5269 u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2313,Z5982,Z2313,Z2313⟩,⟨Z3175,(R Z6987 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4499,(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z5392,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨Z2585,Z6254,Z2585,Z2585⟩,⟨Z3420,Z7242,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7527,Z88⟩,⟨Z1088,Z4713,Z1088,Z1088⟩,⟨Z1946,Z5682,Z1946,Z1946⟩,⟨(R u117 Z2789 117),Z6526,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3868,(R Z7737 u95 95),(R Z304 u39 39)⟩,⟨Z1224,Z5168,Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z5812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z6726 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4282,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,Z5290,Z1450,Z1450⟩,⟨(R u48 Z2349 48),(R Z6042 u80 80),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3230,(R Z7027 u44 44),Z3230,Z3230⟩⟩,⟨⟨Z879,(R Z4574 u106 106),Z879,Z879⟩,⟨Z1735,(R Z5415 u124 124),Z1735,Z1735⟩,⟨Z2666,(R Z6308 u80 80),Z2666,Z2666⟩,⟨Z3477,(R Z7292 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R Z7577 u64 64),(R u4 Z155 4)⟩,⟨Z1121,Z4732,Z1121,Z1121⟩,⟨Z1974,Z5704,Z1974,Z1974⟩,⟨(R u117 Z2847 117),(R Z6565 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4122,(R Z7767 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5190 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5834,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z6828 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4376,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1505,Z5312,Z1505,Z1505⟩,⟨(R u48 Z2402 48),Z6122,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7085,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R Z942 u27 27),Z4606,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1797 103),(R Z5547 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6342 u80 80),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3534,(R Z7397 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7461 u80 80),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4648,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5575 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6418,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3787,(R (R Z7659 u64 64) u95 95),(R u1 Z176 1)⟩,⟨Z1155,Z5107,Z1155,Z1155⟩,⟨(R u103 Z2026 103),(R (R Z5777 u106 106) u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2904,(R Z6656 u44 44),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),Z4192,Z7812,(R u65 Z431 65)⟩,⟨Z1335,Z5233,Z1335,Z1335⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5870 u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3076 u44 44),(R (R Z6941 u44 44) u80 80),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4418,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u78 Z1543 78),(R (R Z5376 u106 106) u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),Z6194,(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3378,(R Z7172 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R Z7487 u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z4694,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5668 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),Z6482,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,(R Z7692 u44 44),(R Z250 u14 14)⟩,⟨(R Z1206 u32 32),(R Z5153 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2066 103),Z5794,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2927 57),(R (R Z6687 u44 44) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4242 u124 124),(R Z7842 u64 64),(R u79 Z526 79)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5275 u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2320,(R Z5994 u95 95),Z2320,Z2320⟩,⟨(R Z3182 u64 64),(R (R Z7004 u44 44) u95 95),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z5396,Z1680,Z1680⟩,⟨Z2621,(R Z6273 u44 44),Z2621,Z2621⟩,⟨Z3427,(R Z7256 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R Z7541 u44 44),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z4717,Z1099,Z1099⟩,⟨Z1951,Z5686,Z1951,Z1951⟩,⟨(R u53 Z2810 53),Z6541,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3876,(R Z7747 u64 64),(R u79 Z321 79)⟩,⟨Z1235,(R Z5178 u114 114),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5816,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z6747 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4301 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1464,(R (R Z5300 u114 114) u124 124),Z1464,Z1464⟩,⟨Z2354,Z6061,Z2354,Z2354⟩,⟨(R Z3235 u64 64),(R Z7033 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z888,(R Z4582 u106 106),Z888,Z888⟩,⟨(R Z1760 u106 106),Z5523,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2671,(R (R Z6314 u80 80) u95 95),Z2671,Z2671⟩,⟨Z3491,(R Z7342 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R Z7607 u44 44),(R u68 Z160 68)⟩,⟨Z1126,Z5065,Z1126,Z1126⟩,⟨(R u103 Z2005 103),(R Z5753 u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2878,(R (R Z6582 u44 44) u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4142,(R (R Z7782 u44 44) u95 95),(R u68 Z367 68)⟩,⟨Z1296,Z5196,Z1296,Z1296⟩,⟨Z2215,(R Z5853 u114 114),Z2215,Z2215⟩,⟨(R u57 Z3000 57),(R Z6869 u44 44),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4390,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5334 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u103 Z2438 103),Z6138,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3323,(R Z7094 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z954 91),Z4618,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z5551,Z1805,Z1805⟩,⟨(R Z2717 u124 124),Z6350,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3545,(R Z7404 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3598,(R Z7466 u80 80),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z4678 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z5579,Z1865,Z1865⟩,⟨(R u117 Z2743 117),Z6434,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3801,Z7671,(R u1 Z192 1)⟩,⟨Z1167,Z5113,Z1167,Z1167⟩,⟨Z2030,(R Z5781 u106 106),Z2030,Z2030⟩,⟨Z2908,Z6666,Z2908,Z2908⟩⟩,⟨⟨Z456,Z4200,(R Z7823 u44 44),Z456⟩,⟨Z1339,Z5250,Z1339,Z1339⟩,⟨(R (R Z2293 u112 112) u124 124),Z5954,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6966 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4475 u106 106),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1568,(R Z5381 u106 106),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6212,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R (R Z7197 u44 44) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,Z7502,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5672,Z1928,Z1928⟩,⟨(R u53 Z2761 53),Z6494,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,Z7708,(R u78 Z263 78)⟩,⟨Z1212,Z5157,Z1212,Z1212⟩,⟨Z2083,(R (R Z5804 u114 114) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6694,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4250,(R (R Z7847 u44 44) u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5281,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2328,Z6008,Z2328,Z2328⟩,⟨Z3199,Z7014,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z845 65),Z4511,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5407 u114 114),Z1712,Z1712⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R Z7557 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z4722 u124 124),Z1105,Z1105⟩,⟨Z1963,(R Z5696 u114 114),Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R Z6549 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,Z7755,(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5182 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2157 u44 44),(R Z5826 u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2948 57),(R Z6785 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4305,Z618,Z618⟩,⟨Z1472,(R Z5304 u124 124),Z1472,Z1472⟩,⟨(R u48 Z2362 48),(R Z6082 u44 44),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3259 u95 95),Z7042,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4587 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨Z2678,(R Z6328 u80 80),Z2678,Z2678⟩,⟨Z3500,(R Z7376 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3759,Z7621,(R u68 Z164 68)⟩,⟨Z1131,Z5076,Z1131,Z1131⟩,⟨(R u103 Z2011 103),(R (R Z5758 u106 106) u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2884 u64 64),Z6602,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4166 u114 114),(R (R Z7788 u44 44) u95 95),(R Z384 u80 80)⟩,⟨Z1304,Z5204,Z1304,Z1304⟩,⟨Z2221,(R Z5858 u114 114),Z2221,Z2221⟩,⟨(R u57 Z3011 57),(R (R Z6877 u44 44) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4402,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1528 96),Z5338,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6150 u44 44),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3337,Z7125,Z3337,Z3337⟩⟩,⟨⟨Z970,(R Z4628 u114 114),Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5556 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3550,(R Z7417 u80 80),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R Z7431 u80 80),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R Z4637 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5562,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6386,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3776,(R Z7629 u64 64),(R u68 Z169 68)⟩,⟨Z1141,Z5084,Z1141,Z1141⟩,⟨(R u103 Z2018 103),(R Z5764 u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2895,Z6622,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z396 1),Z4182,(R (R Z7796 u64 64) u95 95),(R u1 Z396 1)⟩,⟨Z1317,(R Z5225 u106 106),Z1317,Z1317⟩,⟨Z2235,(R Z5863 u124 124),Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z6900 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4407,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),(R Z5357 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2456 48),(R Z6166 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3355,(R Z7136 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R (R Z7478 u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z1023,(R Z4685 u114 114),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5584 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2749 117),Z6454,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R Z7678 u44 44),(R u65 Z208 65)⟩,⟨(R Z1181 u95 95),(R Z5132 u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u48 Z2047 48),(R (R Z5786 u106 106) u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2916 57),(R Z6676 u44 44),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4220,(R Z7832 u64 64),(R u78 Z478 78)⟩,⟨(R u91 Z1381 91),Z5256,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2302,(R Z5972 u80 80),Z2302,Z2302⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6978,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4496,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u96 Z1650 96),Z5388,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2576,(R Z6234 u80 80),Z2576,Z2576⟩,⟨Z3415,(R Z7214 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7521 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4710 u124 124),Z1076,Z1076⟩,⟨Z1939,Z5678,Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R Z6516 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,Z3862,Z7727,Z277⟩,⟨Z1221,Z5164,Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z6710 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4267,(R Z7852 u64 64),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),Z5287,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,Z6020,Z2346,Z2346⟩,⟨Z3208,(R Z7022 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z871,(R (R Z4568 u106 106) u114 114),Z871,Z871⟩,⟨Z1726,(R Z5412 u124 124),Z1726,Z1726⟩,⟨Z2662,(R Z6302 u80 80),Z2662,Z2662⟩,⟨Z3472,(R (R Z7286 u44 44) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3718,Z7567,(R u4 Z152 4)⟩,⟨Z1116,Z4729,Z1116,Z1116⟩,⟨Z1971,Z5701,Z1971,Z1971⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6560,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3885,(R (R Z7762 u44 44) u64 64),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5187 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z6805 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4311,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨(R u78 Z2394 78),(R Z6112 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u96 Z3294 96),(R Z7072 u80 80),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4600 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1791 u39 39),(R Z5543 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2691,(R Z6336 u80 80),Z2691,Z2691⟩,⟨Z3528,(R Z7389 u44 44),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3587,(R (R Z7448 u44 44) u80 80),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4642,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5572 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6406,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3783,(R Z7647 u44 44),(R u68 Z173 68)⟩,⟨Z1151,Z5103,Z1151,Z1151⟩,⟨(R u103 Z2023 103),(R (R Z5774 u106 106) u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2901,Z6646,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z418 65),Z4187,(R Z7809 u44 44),(R u65 Z418 65)⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨Z2239,(R Z5867 u124 124),Z2239,Z2239⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6931 u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4414,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5362,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6186,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3373,(R Z7164 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3621,(R (R (R Z7482 u44 44) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R Z4690 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5664 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2754 53),(R Z6474 u44 44),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3830,(R Z7684 u64 64),Z228⟩,⟨Z1198,(R Z5148 u106 106),Z1198,Z1198⟩,⟨(R u103 Z2059 103),Z5791,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2921 57),(R Z6682 u44 44),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4231 u114 114),(R (R Z7836 u44 44) u64 64),(R Z515 u15 15)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5271 u106 106) u114 114),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2316,Z5986,Z2316,Z2316⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4500,(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5393,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2613,Z6262,Z2613,Z2613⟩,⟨Z3422,(R Z7243 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3677,Z7528,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z4714,Z1090,Z1090⟩,⟨Z1948,Z5683,Z1948,Z1948⟩,⟨Z2806,(R Z6530 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3873,(R (R Z7740 u64 64) u95 95),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1226 96),(R Z5169 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2123 121),Z5813,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z6730 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4290 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1453,Z5291,Z1453,Z1453⟩,⟨(R u48 Z2350 48),Z6046,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3232 u64 64),(R Z7028 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z882,(R Z4576 u106 106),Z882,Z882⟩,⟨Z1736,(R Z5416 u124 124),Z1736,Z1736⟩,⟨Z2667,(R Z6309 u80 80),Z2667,Z2667⟩,⟨Z3483,(R (R Z7302 u44 44) u80 80),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,Z7586,(R u4 Z156 4)⟩,⟨Z1123,Z5061,Z1123,Z1123⟩,⟨Z1975,(R Z5705 u124 124),Z1975,Z1975⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6566 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4126,(R (R Z7775 u64 64) u95 95),(R u4 Z353 4)⟩,⟨Z1288,(R Z5191 u124 124),Z1288,Z1288⟩,⟨(R Z2210 u44 44),(R Z5835 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2979 121),(R Z6843 u44 44),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4382 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1507,(R Z5330 u106 106),Z1507,Z1507⟩,⟨(R u48 Z2404 48),Z6126,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩,⟨⟨(R u91 Z945 91),(R Z4610 u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1799,(R (R Z5548 u106 106) u124 124),Z1799,Z1799⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6344 u80 80),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3536,(R Z7400 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7462 u80 80),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4674 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5576 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6422,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3789,Z7660,(R u1 Z180 1)⟩,⟨Z1158,(R Z5109 u114 114),Z1158,Z1158⟩,⟨(R u103 Z2027 103),(R (R Z5778 u106 106) u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2905,Z6658,Z2905,Z2905⟩⟩,⟨⟨Z436,Z4197,(R Z7814 u64 64),Z436⟩,⟨Z1336,Z5234,Z1336,Z1336⟩,⟨(R (R Z2290 u106 106) u112 112),Z5871,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6945 u64 64) u80 80),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4420,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1544,(R Z5378 u106 106),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7187 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R (R Z7488 u64 64) u80 80),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z4696,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z6486,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,Z3839,Z7695,Z251⟩,⟨(R Z1207 u32 32),(R (R Z5154 u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2068,Z5795,Z2068,Z2068⟩,⟨(R u57 Z2928 57),(R (R Z6688 u44 44) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4244 u124 124),(R Z7843 u44 44),(R u91 Z529 91)⟩,⟨Z1394,(R Z5276 u106 106),Z1394,Z1394⟩,⟨Z2322,Z5998,Z2322,Z2322⟩,⟨Z3183,(R Z7005 u95 95),Z3183,Z3183⟩⟩,⟨⟨Z833,Z4508,Z833,Z833⟩,⟨(R u65 Z1689 65),(R Z5403 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,(R Z6274 u44 44),Z2622,Z2622⟩,⟨Z3428,(R (R Z7260 u44 44) u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z7544,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z4718,Z1100,Z1100⟩,⟨Z1954,(R Z5693 u114 114),Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z6545,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3877,(R Z7749 u44 44),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u57 Z1242 57),(R Z5179 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R Z5823 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),(R Z6759 u44 44),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4302 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R Z5301 u114 114),Z1469,Z1469⟩,⟨Z2356,Z6070,Z2356,Z2356⟩,⟨Z3237,(R Z7035 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z895,(R Z4584 u106 106),Z895,Z895⟩,⟨(R (R Z1762 u106 106) u114 114),Z5524,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2674,(R Z6318 u80 80),Z2674,Z2674⟩,⟨Z3493,(R Z7357 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R Z7611 u64 64),(R u68 Z161 68)⟩,⟨Z1127,(R Z5067 u114 114),Z1127,Z1127⟩,⟨(R u103 Z2007 103),(R (R Z5755 u106 106) u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2880 u64 64),(R (R Z6584 u44 44) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4150 u106 106),(R Z7785 u95 95),(R u68 Z372 68)⟩,⟨Z1299,(R Z5198 u106 106),Z1299,Z1299⟩,⟨Z2216,(R Z5855 u114 114),Z2216,Z2216⟩,⟨(R u57 Z3001 57),Z6871,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4392,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5335,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2439,Z6142,Z2439,Z2439⟩,⟨Z3325,(R Z7113 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u91 Z958 91),Z4619,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1808 103),(R Z5553 u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6354,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3546,(R (R Z7406 u44 44) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R (R Z7467 u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4679 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u117 Z2744 117),Z6442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3803,(R Z7672 u64 64),(R u1 Z193 1)⟩,⟨(R Z1176 u95 95),Z5114,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u48 Z2041 48),(R Z5782 u106 106),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2909,(R Z6670 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z461 u14 14),Z4206,(R Z7824 u44 44),(R Z461 u14 14)⟩,⟨Z1340,(R Z5252 u114 114),Z1340,Z1340⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5958,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6967,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4480,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5382,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6214 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z7198 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,Z7510,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4704,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,(R Z5674 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z264,Z3858,(R Z7718 u44 44),Z264⟩,⟨(R u96 Z1213 96),(R Z5159 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),(R Z5805 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),(R Z6698 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4252,(R (R Z7848 u44 44) u64 64),Z546⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5282 u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2334,(R Z6009 u44 44),Z2334,Z2334⟩,⟨Z3200,(R Z7015 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z849 65),Z4512,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5408,Z1718,Z1718⟩,⟨Z2639,Z6286,Z2639,Z2639⟩,⟨Z3445,(R Z7278 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3710,(R Z7558 u44 44),(R u4 Z143 4)⟩,⟨Z1108,(R Z4724 u124 124),Z1108,Z1108⟩,⟨Z1965,(R Z5697 u114 114),Z1965,Z1965⟩,⟨(R u117 Z2834 117),(R Z6550 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,(R Z7758 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5183,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u44 44),(R Z5827 u114 114),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6787 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z619,Z4306,Z619,Z619⟩,⟨Z1473,Z5305,Z1473,Z1473⟩,⟨Z2365,(R Z6084 u44 44),Z2365,Z2365⟩,⟨(R Z3260 u95 95),(R Z7048 u44 44),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4588 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1787 u39 39),(R Z5529 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,(R (R Z6329 u44 44) u80 80),Z2679,Z2679⟩,⟨Z3501,(R Z7378 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3760,(R Z7623 u44 44),(R u68 Z165 68)⟩,⟨Z1134,(R Z5078 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2012 103),(R Z5759 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2885 u64 64),Z6606,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z387,(R Z4168 u114 114),(R (R Z7789 u44 44) u95 95),Z387⟩,⟨Z1305,(R Z5205 u124 124),Z1305,Z1305⟩,⟨Z2222,(R Z5859 u114 114),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z6880 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4403,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5339,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u79 Z2443 79),Z6154,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z973 4),Z4630,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5557,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3563,(R (R Z7418 u44 44) u80 80),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R (R Z7433 u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z4638 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5563 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6394,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3778,(R Z7632 u64 64),(R u68 Z170 68)⟩,⟨Z1146,(R Z5085 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2020 103),(R (R Z5765 u106 106) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2898,(R Z6626 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z398 1),Z4184,(R Z7802 u64 64),(R u1 Z398 1)⟩,⟨Z1325,Z5226,Z1325,Z1325⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6910,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4408,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1537 96),Z5359,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u48 Z2458 48),Z6170,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3357,(R (R Z7144 u64 64) u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R (R Z7479 u44 44) u80 80),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z4686 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z5585 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6457 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R Z7679 u44 44),(R u65 Z212 65)⟩,⟨Z1182,(R Z5135 u124 124),Z1182,Z1182⟩,⟨(R u48 Z2050 48),(R (R Z5787 u106 106) u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2917 57),(R Z6677 u44 44),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4222,(R Z7833 u44 44),(R Z490 u106 106)⟩,⟨(R u91 Z1387 91),Z5257,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2308,Z5974,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6979,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4497,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5389,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2581,(R Z6236 u80 80),Z2581,Z2581⟩,⟨Z3417,(R Z7233 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3672,Z7523,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R Z4711 u124 124),Z1079,Z1079⟩,⟨Z1942,Z5679,Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6518,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,Z3863,Z7728,Z281⟩,⟨(R u96 Z1222 96),(R Z5166 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),Z5810,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),(R Z6716 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z5288,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,Z6022,Z2347,Z2347⟩,⟨Z3209,Z7025,Z3209,Z3209⟩⟩,⟨⟨Z873,(R Z4570 u106 106),Z873,Z873⟩,⟨Z1729,Z5413,Z1729,Z1729⟩,⟨Z2663,(R Z6304 u80 80),Z2663,Z2663⟩,⟨Z3473,Z7287,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7574,(R u4 Z153 4)⟩,⟨Z1118,Z4730,Z1118,Z1118⟩,⟨Z1972,(R Z5702 u124 124),Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z6561,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3886,Z7763,(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5188,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2204,(R Z5832 u124 124),Z2204,Z2204⟩,⟨(R u57 Z2954 57),(R Z6817 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4312,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1499 u95 95),(R Z5310 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6114,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u96 Z3299 96),(R (R Z7077 u44 44) u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z940,Z4602,Z940,Z940⟩,⟨(R u103 Z1792 103),(R (R Z5545 u106 106) u114 114),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2698,(R Z6338 u80 80),Z2698,Z2698⟩,⟨Z3530,(R (R Z7391 u44 44) u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7452 u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4644,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R Z5573 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6409,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3784,(R Z7651 u64 64),(R u68 Z174 68)⟩,⟨Z1152,(R Z5105 u106 106),Z1152,Z1152⟩,⟨(R u103 Z2024 103),(R (R Z5775 u106 106) u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2902,(R Z6650 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z424 65),Z4188,(R Z7810 u44 44),(R u65 Z424 65)⟩,⟨Z1330,Z5231,Z1330,Z1330⟩,⟨Z2240,Z5868,Z2240,Z2240⟩,⟨(R Z3074 u64 64),(R Z6934 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4415,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1541 96),(R Z5373 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z6190,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3375,(R (R Z7166 u44 44) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7483 u80 80),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R Z4691 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5666 u106 106) u114 114),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2755 53),(R Z6476 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z238,Z3833,(R Z7686 u64 64),Z238⟩,⟨(R Z1203 u32 32),(R Z5149 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2060 103),Z5792,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2922 57),(R (R Z6685 u44 44) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4238,(R Z7839 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),(R Z5273 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2318,Z5989,Z2318,Z2318⟩,⟨(R Z3180 u64 64),(R Z6996 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4502 u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5394 u124 124),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2618,Z6270,Z2618,Z2618⟩,⟨Z3424,Z7244,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,(R Z7530 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z4715,Z1093,Z1093⟩,⟨Z1949,(R Z5684 u124 124),Z1949,Z1949⟩,⟨(R u53 Z2807 53),Z6537,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3874,Z7744,(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1228 96),Z5170,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R Z5814 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6732,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1459,(R Z5298 u114 114),Z1459,Z1459⟩,⟨(R u48 Z2351 48),Z6050,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3233 u64 64),(R Z7029 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4578 u106 106) u124 124),Z885,Z885⟩,⟨Z1738,Z5417,Z1738,Z1738⟩,⟨Z2668,(R Z6310 u80 80),Z2668,Z2668⟩,⟨Z3488,(R (R Z7306 u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R Z7601 u95 95),(R u4 Z157 4)⟩,⟨Z1124,(R Z5063 u106 106),Z1124,Z1124⟩,⟨Z1976,(R Z5706 u124 124),Z1976,Z1976⟩,⟨Z2859,(R Z6568 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z4128,(R (R Z7777 u44 44) u95 95),(R u68 Z361 68)⟩,⟨Z1291,Z5192,Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R Z5836 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z6847 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4386,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1509,Z5331,Z1509,Z1509⟩,⟨(R u48 Z2407 48),Z6129,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,(R Z7090 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z948 91),(R Z4612 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1802 103),(R Z5549 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2715 u114 114),(R (R Z6346 u64 64) u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3538,(R Z7401 u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R (R Z7463 u44 44) u80 80),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4676 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5577,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6426,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3799,Z7665,(R u1 Z181 1)⟩,⟨Z1161,Z5111,Z1161,Z1161⟩,⟨(R u103 Z2028 103),(R Z5779 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2906,Z6660,Z2906,Z2906⟩⟩,⟨⟨Z440,Z4198,(R Z7817 u64 64),Z440⟩,⟨Z1337,(R Z5248 u106 106),Z1337,Z1337⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5872 u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6954 u44 44),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4473 u106 106),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u78 Z1545 78),(R (R Z5379 u106 106) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z7188 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z4698 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z5670 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3840,(R (R Z7700 u44 44) u95 95),(R Z254 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5155 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,(R Z5802 u114 114),Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z6690,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4246,(R Z7844 u44 44),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1409,Z5277,Z1409,Z1409⟩,⟨Z2323,Z6002,Z2323,Z2323⟩,⟨Z3196,(R (R Z7008 u64 64) u95 95),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z840 65),Z4509,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5404 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6275 u44 44),Z2623,Z2623⟩,⟨Z3430,(R (R Z7264 u64 64) u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R Z7545 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z4719,Z1101,Z1101⟩,⟨Z1957,(R Z5694 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z6546,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3878,(R Z7753 u64 64),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1244 57),(R (R Z5180 u114 114) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,(R Z5824 u114 114),Z2145,Z2145⟩,⟨Z2946,(R Z6763 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z595 u80 80),(R Z4303 u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1470,(R Z5302 u114 114),Z1470,Z1470⟩,⟨(R u48 Z2359 48),Z6074,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3245,(R Z7036 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z901,(R Z4585 u106 106),Z901,Z901⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5526 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2675,(R Z6322 u80 80),Z2675,Z2675⟩,⟨Z3495,(R Z7361 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3756,(R Z7617 u64 64),(R u68 Z162 68)⟩,⟨Z1128,(R Z5070 u124 124),Z1128,Z1128⟩,⟨(R u103 Z2008 103),(R Z5756 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2881 u64 64),(R Z6594 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4154,(R (R Z7786 u64 64) u95 95),(R u68 Z373 68)⟩,⟨Z1300,Z5199,Z1300,Z1300⟩,⟨Z2217,(R Z5856 u114 114),Z2217,Z2217⟩,⟨(R u57 Z3002 57),(R Z6874 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4398 u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5336,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u79 Z2440 79),Z6146,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3327,(R Z7117 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z961 91),Z4620,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6358,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3547,(R Z7407 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R (R Z7469 u44 44) u80 80),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z4680 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z5581 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z6446 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R Z7673 u44 44),(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),(R Z5128 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u48 Z2044 48),(R (R Z5783 u106 106) u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2910,(R Z6672 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z462 u14 14),Z4208,(R Z7825 u44 44),(R Z462 u14 14)⟩,⟨(R u91 Z1369 91),Z5253,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,Z5962,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1643 96),(R Z5384 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6218,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,(R (R Z7201 u64 64) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R Z7511 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z4706,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z5675,Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3859,(R Z7723 u44 44),(R u78 Z268 78)⟩,⟨(R u96 Z1216 96),Z5161,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),(R Z5806 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z6702,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4258,Z7849,(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5283,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2342,(R Z6010 u44 44),Z2342,Z2342⟩,⟨Z3205,(R Z7017 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z854 65),(R Z4556 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,(R Z5409 u124 124),Z1720,Z1720⟩,⟨Z2649,(R Z6294 u80 80),Z2649,Z2649⟩,⟨Z3469,(R Z7282 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3712,(R (R Z7560 u44 44) u64 64),(R u4 Z144 4)⟩,⟨Z1113,(R Z4726 u124 124),Z1113,Z1113⟩,⟨Z1968,Z5698,Z1968,Z1968⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6552 u44 44),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3882,(R Z7759 u44 44),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5184 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u44 44),Z5828,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z6788 u44 44) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4307,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1495 u95 95),Z5306,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨(R Z3261 u95 95),(R Z7052 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z915 u114 114),Z4590,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1788 u39 39),Z5530,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2680,(R (R Z6330 u44 44) u80 80),Z2680,Z2680⟩,⟨Z3503,(R Z7383 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,(R Z7624 u44 44),(R u68 Z166 68)⟩,⟨Z1135,Z5079,Z1135,Z1135⟩,⟨(R u103 Z2013 103),(R Z5760 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2892,(R Z6610 u44 44),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R (R (R Z7790 u44 44) u64 64) u95 95),(R u1 Z389 1)⟩,⟨Z1310,Z5206,Z1310,Z1310⟩,⟨Z2223,(R (R Z5860 u114 114) u124 124),Z2223,Z2223⟩,⟨(R u121 Z3036 121),(R Z6882 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4404,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1530 96),(R Z5353 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u103 Z2444 103),Z6158,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3351,(R Z7127 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z976 4),Z4631,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6374,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3564,(R Z7419 u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7434 u80 80),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4639 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z5564,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6398 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3780,Z7641,(R u68 Z171 68)⟩,⟨Z1147,Z5086,Z1147,Z1147⟩,⟨(R u103 Z2021 103),(R Z5766 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2899,(R Z6634 u44 44),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z401 1),Z4185,(R Z7803 u44 44),(R u1 Z401 1)⟩,⟨Z1326,Z5227,Z1326,Z1326⟩,⟨Z2237,Z5865,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6912 u44 44),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4410 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5360 u124 124),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u48 Z2463 48),(R Z6174 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3359,(R Z7162 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7480 u44 44) u80 80),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z4687 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z5586,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z6462,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R (R Z7681 u44 44) u64 64),(R u65 Z213 65)⟩,⟨Z1186,Z5136,Z1186,Z1186⟩,⟨(R Z2053 u39 39),(R Z5788 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2918 57),(R Z6678 u44 44),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4224,(R Z7834 u44 44),Z493⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5268 u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2310,Z5978,Z2310,Z2310⟩,⟨Z3158,(R Z6981 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4498,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5391 u114 114),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2582,Z6253,Z2582,Z2582⟩,⟨Z3418,(R Z7237 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3674,(R Z7526 u44 44),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z4712 u124 124),Z1087,Z1087⟩,⟨Z1945,(R Z5681 u114 114),Z1945,Z1945⟩,⟨(R u117 Z2788 117),Z6524,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3866,(R Z7729 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1223 96),Z5167,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2102 57),(R Z5811 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4278,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5289 u124 124),Z1447,Z1447⟩,⟨Z2348,(R Z6026 u64 64),Z2348,Z2348⟩,⟨Z3211,(R Z7026 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z875,(R Z4572 u106 106),Z875,Z875⟩,⟨Z1734,Z5414,Z1734,Z1734⟩,⟨Z2665,(R Z6306 u80 80),Z2665,Z2665⟩,⟨Z3475,Z7288,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,Z7576,(R u4 Z154 4)⟩,⟨Z1119,Z4731,Z1119,Z1119⟩,⟨Z1973,Z5703,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6562,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3907,(R Z7765 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5189,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z5833,Z2206,Z2206⟩,⟨(R u57 Z2955 57),Z6823,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4374,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1500,(R Z5311 u124 124),Z1500,Z1500⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨(R u96 Z3305 96),(R (R Z7081 u64 64) u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R Z941 u27 27),Z4604,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1796 103),(R Z5546 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2699,(R Z6340 u80 80),Z2699,Z2699⟩,⟨Z3531,(R Z7394 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R (R (R Z7456 u44 44) u80 80) u95 95),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4646,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R Z5574 u114 114) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6410,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3786,(R Z7656 u95 95),Z175⟩,⟨Z1153,Z5106,Z1153,Z1153⟩,⟨(R u103 Z2025 103),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2903,(R Z6654 u44 44),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z430 65),Z4190,(R (R Z7811 u44 44) u64 64),(R u65 Z430 65)⟩,⟨Z1334,(R Z5232 u124 124),Z1334,Z1334⟩,⟨Z2241,(R Z5869 u124 124),Z2241,Z2241⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6940 u80 80),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4416,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5374 u106 106),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6193,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3376,(R Z7169 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7485 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z4692 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5667 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2756 53),Z6478,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3835,(R Z7687 u64 64),(R Z249 u14 14)⟩,⟨Z1205,(R (R Z5151 u106 106) u114 114),Z1205,Z1205⟩,⟨(R u103 Z2062 103),(R Z5793 u124 124),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2926 57),(R (R Z6686 u44 44) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4240,(R Z7841 u64 64),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5274 u106 106) u124 124),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨(R Z3181 u64 64),(R Z7000 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4504 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6272,Z2620,Z2620⟩,⟨Z3425,(R Z7247 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,(R (R Z7538 u64 64) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z4716,Z1098,Z1098⟩,⟨Z1950,Z5685,Z1950,Z1950⟩,⟨(R u53 Z2808 53),Z6538,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3875,Z7746,(R u103 Z317 103)⟩,⟨Z1231,Z5171,Z1231,Z1231⟩,⟨(R u121 Z2126 121),(R Z5815 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z6743 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,(R Z5299 u114 114),Z1461,Z1461⟩,⟨Z2353,Z6054,Z2353,Z2353⟩,⟨(R Z3234 u64 64),(R (R Z7030 u44 44) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z887,(R (R Z4580 u106 106) u124 124),Z887,Z887⟩,⟨Z1739,(R Z5522 u106 106),Z1739,Z1739⟩,⟨Z2669,(R Z6312 u80 80),Z2669,Z2669⟩,⟨Z3489,(R Z7338 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R (R Z7604 u64 64) u95 95),(R u4 Z158 4)⟩,⟨Z1125,Z5064,Z1125,Z1125⟩,⟨(R u103 Z2004 103),Z5707,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2875,(R Z6570 u95 95),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z366 68),Z4134,(R (R Z7781 u64 64) u95 95),(R u68 Z366 68)⟩,⟨Z1293,Z5194,Z1293,Z1293⟩,⟨(R Z2213 u44 44),Z5837,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2999,(R (R Z6855 u64 64) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z633 78),Z4388,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,Z5332,Z1518,Z1518⟩,⟨Z2413,Z6130,Z2413,Z2413⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z952 91),Z4617,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1803 103),(R Z5550 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z6348 u64 64) u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3540,(R Z7403 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7464 u80 80),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4677 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z5578 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z6430 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R Z7666 u64 64),(R u1 Z186 1)⟩,⟨Z1165,(R Z5112 u124 124),Z1165,Z1165⟩,⟨(R u103 Z2029 103),(R (R Z5780 u106 106) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2907,Z6664,Z2907,Z2907⟩⟩,⟨⟨Z450,Z4199,(R Z7822 u64 64),Z450⟩,⟨Z1338,Z5249,Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),Z5914,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4474 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1546 78),(R Z5380 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6210,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,(R Z7191 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7501,Z35⟩,⟨(R u117 Z1062 117),(R Z4700 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,(R Z5671 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2760 53),Z6493,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3841,(R Z7707 u44 44),(R u78 Z262 78)⟩,⟨(R u96 Z1210 96),(R Z5156 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2082 u112 112),(R Z5803 u114 114),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2930 121),Z6692,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4248,(R (R Z7845 u44 44) u64 64),(R u79 Z532 79)⟩,⟨Z1410,(R Z5279 u114 114),Z1410,Z1410⟩,⟨Z2325,Z6006,Z2325,Z2325⟩,⟨Z3198,Z7009,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z843 65),Z4510,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5405 u114 114) u124 124),Z1706,Z1706⟩,⟨Z2634,(R Z6276 u44 44),Z2634,Z2634⟩,⟨Z3441,Z7268,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,(R Z7552 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,Z4720,Z1103,Z1103⟩,⟨Z1961,(R (R Z5695 u114 114) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z6548,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,Z3879,(R Z7754 u44 44),Z334⟩,⟨(R u57 Z1254 57),(R Z5181 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2154,(R (R Z5825 u114 114) u124 124),Z2154,Z2154⟩,⟨(R u57 Z2947 57),(R Z6781 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4304 u124 124),Z599,Z599⟩,⟨Z1471,Z5303,Z1471,Z1471⟩,⟨(R u48 Z2360 48),Z6078,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3258,(R Z7038 u80 80),Z3258,Z3258⟩⟩,⟨⟨Z911,(R Z4586 u106 106),Z911,Z911⟩,⟨(R (R Z1764 u106 106) u114 114),Z5527,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2677,(R Z6326 u80 80),Z2677,Z2677⟩,⟨Z3498,(R (R Z7369 u64 64) u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3758,(R Z7618 u44 44),(R u68 Z163 68)⟩,⟨Z1129,Z5071,Z1129,Z1129⟩,⟨(R u103 Z2010 103),(R Z5757 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2883 u64 64),(R (R Z6597 u64 64) u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4158,(R (R Z7787 u44 44) u95 95),(R u68 Z379 68)⟩,⟨Z1302,Z5200,Z1302,Z1302⟩,⟨Z2220,(R (R Z5857 u114 114) u124 124),Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R Z6875 u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4401,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1527 96),(R Z5337 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 Z2441 103),Z6148,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3331,(R Z7123 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z966,(R Z4626 u114 114),Z966,Z966⟩,⟨Z1818,Z5555,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6361,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3548,(R (R Z7410 u64 64) u80 80),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7472 u80 80),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z4682 u114 114) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5582,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7674,(R u65 Z206 65)⟩,⟨(R Z1179 u95 95),Z5129,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u48 Z2045 48),(R Z5784 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2911,(R Z6673 u44 44),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z467 78),(R Z4214 u106 106),(R (R Z7826 u44 44) u64 64),(R u78 Z467 78)⟩,⟨(R u91 Z1375 91),Z5254,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2296,Z5966,Z2296,Z2296⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6976,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4492 u114 114),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1645 96),Z5386,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6224,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z7205,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,Z7518,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z4708,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1936,Z5676,Z1936,Z1936⟩,⟨(R u117 Z2781 117),Z6512,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3860,(R Z7724 u44 44),(R u78 Z269 78)⟩,⟨(R u96 Z1217 96),(R Z5162 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2091 57),Z5807,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),(R Z6706 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4265,(R Z7850 u64 64),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5284,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2344,Z6014,Z2344,Z2344⟩,⟨Z3206,Z7020,Z3206,Z3206⟩⟩,⟨⟨Z859,(R Z4560 u106 106),Z859,Z859⟩,⟨Z1723,Z5410,Z1723,Z1723⟩,⟨Z2660,(R Z6296 u80 80),Z2660,Z2660⟩,⟨Z3470,(R Z7283 u44 44),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3713,Z7561,(R u4 Z145 4)⟩,⟨Z1114,(R Z4727 u124 124),Z1114,Z1114⟩,⟨Z1969,(R Z5699 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2836 117),Z6553,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3883,(R Z7760 u44 44),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z5185,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R Z5829 u124 124),Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4309,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1496 u95 95),(R Z5307 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u78 Z2383 78),Z6102,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3263 u95 95),(R Z7068 u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z916 u114 114),Z4592,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨Z2681,(R (R Z6332 u44 44) u80 80),Z2681,Z2681⟩,⟨Z3505,(R Z7387 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R Z7625 u44 44),(R u68 Z167 68)⟩,⟨Z1137,Z5080,Z1137,Z1137⟩,⟨(R u103 Z2014 103),(R (R Z5762 u106 106) u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2893,Z6614,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z392 1),Z4174,(R (R Z7793 u64 64) u95 95),(R u1 Z392 1)⟩,⟨Z1311,Z5207,Z1311,Z1311⟩,⟨Z2224,(R (R Z5861 u114 114) u124 124),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z6883 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4405,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1532 78),Z5354,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6160,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3352,(R Z7132 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z978 4),Z4634,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5560 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2727 53),Z6378,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3566,(R Z7428 u80 80),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37004 ok37004)
