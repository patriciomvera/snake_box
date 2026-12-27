import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37709 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 7305703364793423233038) (lf 155653)) (node (lf 55528894308389) (lf 116556286296069) (lf 7674674284960909033504) (lf 55528894308389)) (node (lf 4228341807) (lf 9371909859828724056118) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 1022413882771505178) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1646745) (lf 3359043) (lf 7969714097152671875092) (lf 1646745)) (node (lf 12550758539) (lf 1080958476085477420) (lf 7010609516003201613862) (lf 12550758539)) (node (lf 47834057990211) (lf 981896877275037772) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 101161714286648) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3457383) (lf 7010483406417541988374) (lf 1543675923)) (node (lf 12550840499) (lf 963870381587218478) (lf 972878680756518968) (lf 12550840499)) (node (lf 52232104501263) (lf 1080980466855444564) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194641) (lf 6051198665889813790732) (lf 7584194641) (lf 7584194641))) (node (node (lf 50031738707987) (lf 131950321729582) (lf 7674566195271317061658) (lf 50031738707987)) (node (lf 3825655861) (lf 837768494790950964) (lf 3825655861) (lf 3825655861)) (node (lf 52232775721031) (lf 1022425976460066828) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 8191246158425383026700) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3408159) (lf 7674692289463813898254) (lf 1204359)) (node (lf 125906229502117) (lf 119854821228549) (lf 7969849211738563002400) (lf 125906229502117)) (node (lf 516157) (lf 918836583800078394) (lf 516157) (lf 516157)) (node (lf 14967054497) (lf 1022421579755667488) (lf 14967054497) (lf 14967054497))) (node (node (lf 11476885643) (lf 3490125) (lf 8191147083631627206676) (lf 11476885643)) (node (lf 130304007577765) (lf 837764096744439852) (lf 7231970450385677025328) (lf 130304007577765)) (node (lf 5973286983) (lf 1144026463994871884) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1022435875286089788) (lf 811083) (lf 811083))) (node (node (lf 46732801155093) (lf 3359091) (lf 747680007689912342) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 117653516173358) (lf 8191246184813662093372) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 1080981566635507798) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 7305586270103599759372) (lf 974947) (lf 974947))) (node (node (lf 12684894349) (lf 1144013269854748679) (lf 8191183115727181119514) (lf 12684894349)) (node (lf 33539064487963) (lf 8412670159695316156468) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631447) (lf 1022420479036063758) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 8191020979543525720078) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1351813) (lf 3375405) (lf 8191237152325639897102) (lf 1351813)) (node (lf 819747502366670982) (lf 126451891093509) (lf 87967910297632) (lf 819747502366670982)) (node (lf 401441) (lf 9371909862027747311674) (lf 401441) (lf 401441)) (node (lf 1859747) (lf 124805576359972) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3490133) (lf 7231979442191768993812) (lf 1171471)) (node (lf 34637770711055) (lf 94566322126892) (lf 7969930285327948841008) (lf 34637770711055)) (node (lf 6107537483) (lf 119855089664078) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 124807723843652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782145171) (lf 3506557) (lf 7010609507207108591638) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1080983764853276718) (lf 972881980096708670) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1035953266943115364) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 738667310877016076) (lf 2056419) (lf 2056419))) (node (node (lf 6375612431) (lf 102263507845178) (lf 936833391063072794) (lf 6375612431)) (node (lf 9224218816401005428890) (lf 8855473082258443518004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384981) (lf 1022413882368851988) (lf 14564384981) (lf 14564384981)) (node (lf 140204310388927) (lf 5903651735997144842254) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 335897) (lf 3408183) (lf 7231799298206673846292) (lf 335897)) (node (lf 11342766245) (lf 8322482181) (lf 855774095328395300) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 112158508171340) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65428391796839) (lf 1022421580829409328) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5435957261) (lf 3473755) (lf 81370840530964) (lf 5435957261)) (node (lf 7583703057) (lf 9371981911925203976236) (lf 7674701319752812838968) (lf 7583703057)) (node (lf 59929625468941) (lf 963886876543598676) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906480301) (lf 15234564188) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 1035922481355735084) (lf 882787996511272982) (lf 5973155865)) (node (lf 101717107859607) (lf 819754093462863924) (lf 114356189364304) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 138001326563388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 828739304229896204) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 112159112527948) (lf 7010510433512864399392) (lf 1318945)) (node (lf 12685058221) (lf 7822338321638029361206) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1022408384944848918) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024113) (lf 720654011879129102) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 8191147080333092323342) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1144030862041055239) (lf 828750299346173984) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 8486529194683838267446) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376087631) (lf 1022424877887946778) (lf 6376087631) (lf 6376087631))) (node (node (lf 1006739467) (lf 3260741) (lf 7010501419716539875348) (lf 1006739467)) (node (lf 26941055082509) (lf 6862999537914772619308) (lf 7674701309857208188966) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 1026932873280389196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1022439173552586808) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3422773267) (lf 3228009) (lf 7969714098252183502870) (lf 3422773267)) (node (lf 12282388643) (lf 100063880069166) (lf 999900279326097464) (lf 12282388643)) (node (lf 100949364644900102929432590) (lf 1144030862041350228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7583965233) (lf 7674512144379207122956) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627467) (lf 8926494766) (lf 7674584209669826576410) (lf 12550627467)) (node (lf 8120639541) (lf 918833288352202804) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907527) (lf 1022439170599796748) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 936825695286984716) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3359011) (lf 846754802251038734) (lf 1335435)) (node (lf 8412526040113556504708) (lf 119855828140122) (lf 7305793446681575456800) (lf 8412526040113556504708)) (node (lf 4228259873) (lf 9371864826031473524794) (lf 4228259873) (lf 4228259873)) (node (lf 122060287901856) (lf 1022435873407041568) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 42334217707533) (lf 3457359) (lf 7231952420594004721684) (lf 42334217707533)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 846773493143404592) (lf 103915460010125)) (node (lf 7047028805) (lf 116556286296142) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022439173821022268) (lf 1958125) (lf 1958125))) (node (node (lf 10182981059645284720644) (lf 3506547) (lf 7969786155846221561878) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 131948912164910) (lf 936852083566051388) (lf 101716973740181)) (node (lf 132505178579089) (lf 1026940569861783642) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 675616916899020812) (lf 811091) (lf 811091))) (node (node (lf 103364831690900) (lf 981884783385329718) (lf 7674692296060883664922) (lf 103364831690900)) (node (lf 94905178124558541550665754) (lf 954862085371232308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 1022424877082640398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 6124994650483552600078) (lf 2056411) (lf 2056411)))) (node (node (node (lf 188423) (lf 3359023) (lf 936826793993306126) (lf 188423)) (node (lf 1035927981061849222) (lf 126452897906790) (lf 747687705076613156) (lf 1035927981061849222)) (node (lf 13624713411) (lf 1026922977675739194) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 846767996055027750) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723237347941498886) (lf 3473751) (lf 855765299235373076) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 954857687324721196) (lf 96764003319856) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 125352647884878) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1022435875957178438) (lf 7584194637) (lf 7584194637))) (node (node (lf 963870386017198214) (lf 3441023) (lf 846759199492243478) (lf 963870386017198214)) (node (lf 34638441930775) (lf 125352647884846) (lf 8191246189211708604484) (lf 34638441930775)) (node (lf 14430134419) (lf 125352648048740) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 6375563287) (lf 1144016568389681159) (lf 999883785980575770) (lf 6375563287)) (node (lf 4094124077) (lf 1080962874669400116) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 855765299705135124) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678910) (lf 7010456380421731205134) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3522871) (lf 675621314945531924) (lf 1187975)) (node (lf 12416524453) (lf 139646433427461) (lf 936838889426518052) (lf 12416524453)) (node (lf 125908377182403) (lf 8486457149184428113996) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1022435874480783408) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731956877) (lf 3277149) (lf 6936669408524805292054) (lf 9731956877)) (node (lf 97318323159184) (lf 94566322470956) (lf 855785091249979448) (lf 97318323159184)) (node (lf 130306155323589) (lf 981901275053113428) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 5682236762817187397644) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877015) (lf 94567060668460) (lf 8191291199919214952470) (lf 14563877015)) (node (lf 105015642841239) (lf 8486322028001467220020) (lf 999917871512141912) (lf 105015642841239)) (node (lf 117112149942421) (lf 1022399588180606988) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 846753701934104588) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319057) (lf 119855827861582) (lf 6789194540624220913696) (lf 1319057)) (node (lf 4228341807) (lf 963870381587415094) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331803290) (lf 1022420479572934678) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227907) (lf 7674584203072756809742) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 7305739393590442262542) (lf 286739)) (node (lf 99517145063587) (lf 1080981567239487574) (lf 7674692299359418548256) (lf 99517145063587)) (node (lf 12819316918) (lf 1035927978175676470) (lf 12819316918) (lf 12819316918)) (node (lf 8523604055) (lf 124804905271322) (lf 8523604055) (lf 8523604055))) (node (node (lf 1812062219) (lf 3211591) (lf 6494001592850987663380) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 8043591158634331406380) (lf 91266445180966) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 1035940072535146572) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 1022421581634715708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3359083) (lf 6789140491931134230550) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 1080966172666970158) (lf 855787289467928636) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 981902374833176662) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990128) (lf 5903633720499123699724) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805797013) (lf 954862086109429812) (lf 7674638252865355120666) (lf 10805797013)) (node (lf 833265998702641304) (lf 1026919677798498356) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295513) (lf 5682263785514463297550) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597603) (lf 3227941) (lf 7969849201842958352398) (lf 1597603)) (node (lf 30239724199971) (lf 1080989263955099748) (lf 7674737335355692335136) (lf 30239724199971)) (node (lf 4094107681) (lf 102262635085882) (lf 4094107681) (lf 4094107681)) (node (lf 1859683) (lf 1022408385884373028) (lf 1859683) (lf 1859683))) (node (node (lf 9887797121270128132100) (lf 3211601) (lf 828743702276407316) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 8855355984270085161004) (lf 855780692398161968) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 1035945568885194830) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022431477373730878) (lf 1958115) (lf 1958115))) (node (node (lf 14295441557) (lf 3449251) (lf 6936804516513626652694) (lf 14295441557)) (node (lf 103916265447573) (lf 116556286296110) (lf 999902477678247996) (lf 103916265447573)) (node (lf 1728595) (lf 1035947769384976474) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 2214813719) (lf 100064484622390) (lf 7305766421785276301338) (lf 2214813719)) (node (lf 105016045559987) (lf 981883682867068980) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 124804099964942) (lf 1777753) (lf 1777753)) (node (lf 8389501021) (lf 7010438366023221690382) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1237127) (lf 3506479) (lf 78072305647630) (lf 1237127)) (node (lf 3825541159) (lf 131950321795184) (lf 6936804524210208047140) (lf 3825541159)) (node (lf 14161633475) (lf 1080966173204283450) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 1022425978204897318) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9597698182) (lf 3211609) (lf 891794097059708948) (lf 9597698182)) (node (lf 3288719405) (lf 963864886579478572) (lf 7305757431078695960632) (lf 3288719405)) (node (lf 1679437) (lf 131949449314382) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1022435876628267088) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 9060679685) (lf 7305766419586253045782) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 131949449314350) (lf 936856481612562500) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1080990362728530022) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 792710507210866700) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 981896878013235276) (lf 6493992592248802672672) (lf 4228046863)) (node (lf 68723570860077) (lf 1144013269855338548) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189267) (lf 1022431474555158548) (lf 52233044189267) (lf 52233044189267)) (node (lf 8523849849) (lf 8191048001141289992206) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1187973) (lf 3359035) (lf 7969687075554907602964) (lf 1187973)) (node (lf 3959791659) (lf 139646903238780) (lf 7674638259462424887334) (lf 3959791659)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 1022420481854636088) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10805715085) (lf 3375461) (lf 693636812161368086) (lf 10805715085)) (node (lf 131953274978448) (lf 954862082686615598) (lf 882806689014251576) (lf 131953274978448)) (node (lf 8707800064226900869260) (lf 8855464092651374805076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 6789041407241773760524) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 1144008871808172039) (lf 999881586957320214) (lf 12416458905)) (node (lf 135801968320663) (lf 9371765743541136310324) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 1022408384273760268) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 8191210129628363997196) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 8053702661) (lf 7305703374689027883040) (lf 11208532131)) (node (lf 516151) (lf 100063880265782) (lf 516151) (lf 516151)) (node (lf 68725718605909) (lf 1022431474689376278) (lf 68725718605909) (lf 68725718605909)) (node (lf 3547567) (lf 6789149494732342476814) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 8191183109130111352846) (lf 1204357)) (node (lf 125906229436579) (lf 117656066375685) (lf 846764697855688736) (lf 125906229436579)) (node (lf 17047216310) (lf 9372026953419035902006) (lf 17047216310) (lf 17047216310)) (node (lf 17114587351) (lf 1022413883174158368) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 3342663) (lf 7305703368091958116372) (lf 13624254603)) (node (lf 95119232770189) (lf 819749698234925100) (lf 7674674293757002055728) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 1080976069077368908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007725) (lf 1022425979681292348) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 3506539) (lf 6789149499130388987926) (lf 12013756563)) (node (lf 33538930286613) (lf 1080976068271767598) (lf 882808887232200764) (lf 33538930286613)) (node (lf 12396576851988690042896) (lf 1026938371106963542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506990543024) (lf 6789077436038792790028) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12684845205) (lf 98965107179572) (lf 7010591495007622332442) (lf 12684845205)) (node (lf 101717040758936) (lf 98964368638004) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804653084887) (lf 1022408384407977998) (lf 135804653084887) (lf 135804653084887)) (node (lf 8120901689) (lf 7231790287708884205582) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 303109) (lf 3211559) (lf 7305793436785970806798) (lf 303109)) (node (lf 88859811120685952419553286) (lf 125353252061284) (lf 936836690403262496) (lf 88859811120685952419553286)) (node (lf 499745) (lf 9371900854828492554298) (lf 499745) (lf 499745)) (node (lf 811043) (lf 1022424878559035428) (lf 811043) (lf 811043))) (node (node (lf 11611021453) (lf 3342673) (lf 7969840197942238478356) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 1026915279751987244) (lf 882802290967740464) (lf 8707709976289488437388)) (node (lf 14564270277) (lf 1144031961552699470) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 5838675991) (lf 3391869) (lf 7969822184643240591382) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 1080981565829988398) (lf 891817185998585918) (lf 6936804533563976614036)) (node (lf 6107586627) (lf 1144034160576233562) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 7674566187574735667212) (lf 2007219) (lf 2007219))) (node (node (lf 2214780943) (lf 963872583899070522) (lf 855768598575562778) (lf 2214780943)) (node (lf 105015911211163) (lf 8855464075059188760628) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 1022401787740766228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 7969669057857863204878) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204805) (lf 3375413) (lf 6493929535256949604372) (lf 204805)) (node (lf 7046766629) (lf 131950321827952) (lf 828752498369429540) (lf 7046766629)) (node (lf 55531042086981) (lf 1144016568390189114) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 124805710676006) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473615) (lf 3342681) (lf 936830093333495828) (lf 3288473615)) (node (lf 62125695672361) (lf 8855464070661142249516) (lf 8191201146618365050936) (lf 62125695672361)) (node (lf 59929625501773) (lf 139646433460302) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175177933) (lf 124809066020952) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 918828891043889196) (lf 8191210135125922136086) (lf 3825410069)) (node (lf 101717107957911) (lf 139646433427502) (lf 972886377337913414) (lf 101717107957911)) (node (lf 51133264076821) (lf 131949717815408) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 7674674273965792755724) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844508694) (lf 112158239719429) (lf 738678305993293856) (lf 10551960982613844508694)) (node (lf 68723570810925) (lf 8043618185729653817398) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357961242) (lf 137998642249748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040505) (lf 7010483402019495477262) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1253521) (lf 3506491) (lf 6493974571253223391252) (lf 1253521)) (node (lf 11611234467) (lf 918828887084220460) (lf 7010591501604692099110) (lf 11611234467)) (node (lf 8412670172895966150788) (lf 963882478765523020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 882806690289319992) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071633) (lf 3506533) (lf 6125039690877872898070) (lf 14027071633)) (node (lf 3959857203) (lf 1144013269854748718) (lf 8191246182614638837816) (lf 3959857203)) (node (lf 52232238784583) (lf 8855473099850629562452) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114734831) (lf 639588119074684940) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269787) (lf 9060335662) (lf 6789122479731647971354) (lf 1269787)) (node (lf 9076626847213796245654) (lf 7896044232040197341236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1022420478901846028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 882782498953134092) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 9060712526) (lf 8191147090228696973344) (lf 1351717)) (node (lf 1040447) (lf 8043744286519220420662) (lf 1040447) (lf 1040447)) (node (lf 1567320846287716436) (lf 124804636934166) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3227913) (lf 8191102044336818536462) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 7674638246268285353998) (lf 548869)) (node (lf 55528894341157) (lf 116557293224020) (lf 7969822190140798730272) (lf 55528894341157)) (node (lf 69823216705583) (lf 8486484158687564480566) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1022418280818081818) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1646761) (lf 3178821) (lf 720657310414012436) (lf 1646761)) (node (lf 1417261) (lf 94566053429292) (lf 8191201136722760400934) (lf 1417261)) (node (lf 56630687948871) (lf 9371927886321861476428) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 124806918537272) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 3506535) (lf 7231844335302459260950) (lf 1812111379)) (node (lf 12148170915) (lf 981884780365135918) (lf 8191327247407931654200) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 1080980467123880020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161873) (lf 6493920523659648335884) (lf 7584161873) (lf 7584161873))) (node (node (lf 50031738707979) (lf 8053440517) (lf 720660608948895770) (lf 50031738707979)) (node (lf 66524279136309) (lf 837768495059386420) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317923927) (lf 1022431474018287628) (lf 65427317923927) (lf 65427317923927)) (node (lf 17114783975) (lf 891789699013197836) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3473695) (lf 7969840194643703595022) (lf 1335431)) (node (lf 6641602578041397330052) (lf 119855693889626) (lf 855771896305139744) (lf 6641602578041397330052)) (node (lf 4228325425) (lf 8043699252721969889338) (lf 4228325425) (lf 4228325425)) (node (lf 14966988961) (lf 1022424878290599968) (lf 14966988961) (lf 14966988961))) (node (node (lf 13624369291) (lf 3359055) (lf 792714905257377812) (lf 13624369291)) (node (lf 103915728511117) (lf 837764097012875308) (lf 7305757426680649449520) (lf 103915728511117)) (node (lf 7047028807) (lf 981901273039798350) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 103360737542204) (lf 811051) (lf 811051))) (node (node (lf 10182836929063844724740) (lf 3391859) (lf 6789194535126662774806) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 119852807864366) (lf 7969930291925018607676) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 117656066654294) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931))) (node (node (lf 12684796045) (lf 1144013270459334708) (lf 828747000811290650) (lf 12684796045)) (node (lf 33539064422427) (lf 8486457135990288580660) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 855762001170251790) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 5682272792713718054926) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1613957) (lf 3391789) (lf 882783599270068238) (lf 1613957)) (node (lf 1035920284480454790) (lf 126452763656294) (lf 999887085186564128) (lf 1035920284480454790)) (node (lf 4765294659) (lf 8855419042361449857082) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 124805576458276) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3359063) (lf 7305766418486741418004) (lf 3154255887)) (node (lf 61027123585063) (lf 1144008871808450604) (lf 936845485690978352) (lf 61027123585063)) (node (lf 6107553867) (lf 1144034160575987790) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 1022439174357893188) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 3539325) (lf 7305757412386998288406) (lf 819738705199775878)) (node (lf 9002857885867424645268) (lf 119854821228590) (lf 999903577189875774) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 9371981942711529554020) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 8191093036038052151308) (lf 2056403) (lf 2056403))) (node (node (lf 6375858209) (lf 102263507877946) (lf 8191291202118238208026) (lf 6375858209)) (node (lf 9224227823600260169882) (lf 1035926878395613236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441764505) (lf 1022418280415428628) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310257855) (lf 6493947546356924235790) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598041) (lf 3424567) (lf 7674521155976508391444) (lf 598041)) (node (lf 11879653543) (lf 8926494840) (lf 8191246171619522560036) (lf 11879653543)) (node (lf 125907571876035) (lf 1144026463994495052) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 1022424879364341808) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288604689) (lf 3490139) (lf 5903651740395191353366) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 1080958476622889004) (lf 7969849224932702535736) (lf 91882494582086001678942224)) (node (lf 100344827939109294114947140) (lf 963886876812034132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 124809468772446) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 891795195766030358) (lf 10268893333)) (node (lf 135802102669479) (lf 7822239241346715402292) (lf 999913473465630800) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 15234719848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 7010609501709550452748) (lf 7852433461) (lf 7852433461))) (node (node (lf 270361) (lf 112158508154887) (lf 7674593220167616217120) (lf 270361)) (node (lf 103916332548268) (lf 918834387595395126) (lf 103916332548268) (lf 103916332548268)) (node (lf 122610245001371) (lf 1022413882503069718) (lf 122610245001371) (lf 122610245001371)) (node (lf 991345) (lf 8191075022739054264334) (lf 991345) (lf 991345))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 792711606722494478) (lf 155659)) (node (lf 88255274414894044026257412) (lf 1144030862645379156) (lf 7010609512704666730528) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 1026920778652483638) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 1022425977399590938) (lf 8523604059) (lf 8523604059))) (node (node (lf 1812045835) (lf 3293509) (lf 7674584206371291693076) (lf 1812045835)) (node (lf 33538393350157) (lf 7527082324569524437036) (lf 7969849215037097885734) (lf 33538393350157)) (node (lf 98531217821735768226848774) (lf 1026932873548824652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 124806918635576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3260777) (lf 720658409925640214) (lf 10134659219)) (node (lf 12282388627) (lf 1144014369366392878) (lf 7231979464182001549372) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 1144030862041382996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191877809) (lf 666609716838957068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 9060712494) (lf 738675008263716890) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 9371864822732938641460) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232641372183) (lf 124803965845516) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 972854492306014220) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3457315) (lf 7231979438893234110478) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1144034161180262490) (lf 7674728328156437577760) (lf 8412526040113757855876)) (node (lf 516145) (lf 981886979388588090) (lf 516145) (lf 516145)) (node (lf 14899937440) (lf 124805307924512) (lf 14899937440) (lf 14899937440))) (node (node (lf 9887652990688889487364) (lf 3490127) (lf 7674674278363839266836) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 7896125292435443646508) (lf 846773493948710960) (lf 130304812884133)) (node (lf 5973352521) (lf 116556554731598) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 103361073143868) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 3539315) (lf 792716003963699222) (lf 12147925139)) (node (lf 103915996995733) (lf 8053702702) (lf 972880879779774524) (lf 103915996995733)) (node (lf 16174948553) (lf 1026940570130219098) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 7231817308207136849932) (lf 811059) (lf 811059))) (node (node (lf 103364831690892) (lf 1035927978913873974) (lf 846761398515499034) (lf 103364831690892)) (node (lf 94905178124558541550600218) (lf 9371900851529957670964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 1022425976594284558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 6493929531958414721038) (lf 2056379) (lf 2056379)))) (node (node (node (lf 319495) (lf 3408175) (lf 936826794798612494) (lf 319495)) (node (lf 1384489) (lf 1144040758115811430) (lf 6789194542823244169252) (lf 1384489)) (node (lf 14161584323) (lf 1026922977944174650) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 79174434898054) (lf 3490135) (lf 882786896999645204) (lf 79174434898054)) (node (lf 91277957943850287122137102) (lf 9371900847131911159852) (lf 999895881279586352) (lf 91277957943850287122137102)) (node (lf 14698504387) (lf 1080990361923141710) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 124807858061382) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870385950048390) (lf 3473791) (lf 8191201127926667378710) (lf 963870385950048390)) (node (lf 31339772698647) (lf 1080990361923141678) (lf 891820485338775620) (lf 31339772698647)) (node (lf 14698569923) (lf 1144039658134372452) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7674638245168773726220) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 1144016568994218042) (lf 84669375414298) (lf 4228079631)) (node (lf 8389107771) (lf 1080962874937835572) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1022421578950361108) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443547838) (lf 7231817309306648477710) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1253511) (lf 3178809) (lf 5903651739295679725588) (lf 1253511)) (node (lf 12416589993) (lf 139646903238776) (lf 999889283538714660) (lf 12416589993)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 999895880944042032) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715087) (lf 3342685) (lf 7010456384819777716246) (lf 10805715087)) (node (lf 131953275011240) (lf 1144008871808794668) (lf 7674728341350577111096) (lf 131953275011240)) (node (lf 114912724033677) (lf 981901275321548884) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 5903597691702104670220) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 94566926483500) (lf 936831192845123606) (lf 10805780629)) (node (lf 100617327796375) (lf 8855256909476329340980) (lf 122052770775132) (lf 100617327796375)) (node (lf 134704738771141) (lf 1022401787203895308) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705476960436) (lf 8191201122429109239820) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 2617548835) (lf 126452897726542) (lf 6936768493214165762080) (lf 2617548835)) (node (lf 516155) (lf 981884780365332534) (lf 516155) (lf 516155)) (node (lf 1126020317460381850) (lf 855766399216762902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 738668410388643854) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 7674674275065304383502) (lf 548883)) (node (lf 125905424130211) (lf 1080981567373705302) (lf 7969840204539308245024) (lf 125905424130211)) (node (lf 139650796044470) (lf 9371981917422762115126) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604047) (lf 124804905369626) (lf 8523604047) (lf 8523604047))) (node (node (lf 9597722763) (lf 3227975) (lf 747678908983590932) (lf 9597722763)) (node (lf 103915728511147) (lf 810742498980167724) (lf 6936804530807277813808) (lf 103915728511147)) (node (lf 1035937878814244998) (lf 1035940072803582028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487591464) (lf 882808887701962812) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403111059) (lf 3391851) (lf 6936714444521079078934) (lf 10403111059)) (node (lf 1482805) (lf 102262634922030) (lf 8191210156016643063868) (lf 1482805)) (node (lf 44535523155985) (lf 9371927891819419615318) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 6051207673089068548108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805797005) (lf 1080962875541815348) (lf 792718202986954778) (lf 10805797005)) (node (lf 101717040857256) (lf 1035926877187457076) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610110882003) (lf 1022401787338113038) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131065) (lf 5903624714399380570126) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 855762000700489742) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 125352379449349) (lf 7969885240535582031904) (lf 56628540203047)) (node (lf 499769) (lf 102262903521338) (lf 499769) (lf 499769)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491))) (node (node (lf 9887797121270329483268) (lf 3244369) (lf 7010609506107596963860) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 918828890037256236) (lf 8191210149419573297200) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 1080981565829988430) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 1022435875420307518) (lf 1958091) (lf 1958091))) (node (node (lf 14295670933) (lf 3187075) (lf 7010591492808599076886) (lf 14295670933)) (node (lf 101716973625493) (lf 116556554731566) (lf 999902478349353020) (lf 101716973625493)) (node (lf 5839167571) (lf 1080983765390327898) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 6789122472035066576908) (lf 2056437) (lf 2056437))) (node (node (lf 2214813711) (lf 100064618840118) (lf 7674701303260138422298) (lf 2214813711)) (node (lf 105016045559963) (lf 981883683135504436) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603593) (lf 1022439170734014478) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389500989) (lf 7231799294908138962958) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1368199) (lf 3522863) (lf 999877189581914126) (lf 1368199)) (node (lf 7046766631) (lf 131949449314311) (lf 7010591500505180471332) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 1080966173472718906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705543946405) (lf 1022431475763118118) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3227993) (lf 7969930269934786052116) (lf 1187857)) (node (lf 62125695688749) (lf 8855419034664868462636) (lf 7674692312553558081592) (lf 62125695688749)) (node (lf 51132458688581) (lf 131949717749838) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389500973) (lf 124808529150032) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 94567060062252) (lf 7674701301061115166742) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 131949717749806) (lf 999906875724759108) (lf 93696104730989123407757334)) (node (lf 51133264076883) (lf 126452159676518) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131109) (lf 6936804511016068513804) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 1026932874287022156) (lf 6789140497428692369440) (lf 6375530511)) (node (lf 4094074925) (lf 7527109351664846848054) (lf 4094074925) (lf 4094074925)) (node (lf 52233044189211) (lf 1022435872601735188) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523849841) (lf 6493974567954688507918) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253509) (lf 3391803) (lf 693635712649740308) (lf 1253509)) (node (lf 3959808043) (lf 139646433460231) (lf 792724800056721446) (lf 3959808043)) (node (lf 7822338331541218279556) (lf 8486466156383682871372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 855785090914435128) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 3391845) (lf 8191048005539336503318) (lf 11879456909)) (node (lf 1080961228892078224) (lf 1080962874132037678) (lf 7674737348549831868472) (lf 1080961228892078224)) (node (lf 1062963875027697804) (lf 1026937271326900308) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 7010402336126691033100) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 82470352158742) (lf 14563942553)) (node (lf 7010591510958326464662) (lf 7527109350565335220276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 1022413881831981068) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 7305793435686459179020) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 8926462030) (lf 7674638256163890004000) (lf 12013838499)) (node (lf 8523341879) (lf 954863184614424630) (lf 8523341879) (lf 8523341879)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3383707) (lf 7010510423617259749390) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 828740403741523982) (lf 1335429)) (node (lf 99517413531813) (lf 117656804884566) (lf 7231979448788838760480) (lf 99517413531813)) (node (lf 139650796044470) (lf 100063880609846) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612375) (lf 1022418281220735008) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403045515) (lf 3375437) (lf 7674638249566820237332) (lf 10403045515)) (node (lf 103915460059277) (lf 819749698503360556) (lf 828759094633889840) (lf 103915460059277)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 936852083230507068) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3539307) (lf 6936723451720333836310) (lf 14161240211)) (node (lf 31339638464533) (lf 112158239719470) (lf 8191237177614407335996) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1035945570093285462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 6936651388628737638412) (lf 958563) (lf 958563))) (node (node (lf 12684845197) (lf 98964972994612) (lf 7674674281662374150170) (lf 12684845197)) (node (lf 101716906541208) (lf 1144013269854961716) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881943) (lf 1022413881966198798) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 7674512145478718750734) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3227943) (lf 7674728318260832927758) (lf 565253)) (node (lf 100616656707747) (lf 125353386279012) (lf 972865486616985632) (lf 100616656707747)) (node (lf 3825606689) (lf 8855401027962940342330) (lf 3825606689) (lf 3825606689)) (node (lf 1876195) (lf 1022425978070679588) (lf 1876195) (lf 1876195))) (node (node (lf 13758505101) (lf 3375445) (lf 846758099980615700) (lf 13758505101)) (node (lf 34637904994343) (lf 1035922479140945964) (lf 7674737344151785357360) (lf 34637904994343)) (node (lf 14564335817) (lf 1035947767908483150) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 936856481277018180) (lf 2056395) (lf 2056395))) (node (node (lf 5838921751) (lf 3416479) (lf 828744800982728726) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 117655797940270) (lf 936853182272372798) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 1144034160576266330) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 720652912367501324) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 981886982408585274) (lf 7674728324857902694426) (lf 4228128791)) (node (lf 9224227824150620029098) (lf 1026919679140855860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048106303450790821912) (lf 1022405086275698708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523604031) (lf 675618015605342222) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 204817) (lf 3424565) (lf 6789077440436839301140) (lf 204817)) (node (lf 3825606697) (lf 131949717749767) (lf 7010609514903689986084) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 1144016568390221882) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 1022418282294476848) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5435957263) (lf 3359067) (lf 972858889547218964) (lf 5435957263)) (node (lf 7583703085) (lf 1026915281094344748) (lf 846777891995222072) (lf 7583703085)) (node (lf 51132727140365) (lf 8043744303011894837332) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 1022439175700070488) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 94567060324396) (lf 855766399552307222) (lf 5972893717)) (node (lf 105015777091751) (lf 139646433460270) (lf 999907975236386886) (lf 105015777091751)) (node (lf 48933972254741) (lf 1144046255204139120) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 7969822179145682452492) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844508686) (lf 112159112495180) (lf 738678306798600224) (lf 10551960982613844508686)) (node (lf 103916399665325) (lf 837769594302578742) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608357357895706) (lf 1022401787874983958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040497) (lf 7231844330904412749838) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1384593) (lf 3522875) (lf 6789122476433113088020) (lf 1384593)) (node (lf 12550774955) (lf 954857684640055340) (lf 7231952430489609371686) (lf 12550774955)) (node (lf 8412670172896167501956) (lf 8412697194487219961932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1022425979412856888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 3539301) (lf 6493974572352735019030) (lf 14027202705)) (node (lf 3959873587) (lf 837769590141796398) (lf 936849883737489464) (lf 3959873587)) (node (lf 44535523106831) (lf 1035944470581657684) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 8190993956846249820172) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107127827) (lf 117656804573230) (lf 6936696432321592819738) (lf 6107127827)) (node (lf 9076653869361651826838) (lf 8043618184630142189620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1022421578413490188) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 8191237151226128269324) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894275619) (lf 963886877550231636) (lf 792721502327144480) (lf 55528894275619)) (node (lf 34638576148527) (lf 8855401025763917086774) (lf 34638576148527) (lf 34638576148527)) (node (lf 1567320846287716428) (lf 1022405086678351898) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3260681) (lf 6789194530728616263694) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 7969786151448175050766) (lf 90119)) (node (lf 88253503491431971867082756) (lf 116557159039060) (lf 828750298540867616) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 981884782378696758) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 846761398985261082) (lf 6376087639) (lf 6376087639))) (node (node (lf 7379454317793767374980) (lf 3195205) (lf 720657311219318804) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 94566321864748) (lf 846767996390572070) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 8486529206778466173004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 101163324899384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570207763) (lf 3178857) (lf 7305631311597431685142) (lf 5570207763)) (node (lf 12148170899) (lf 1035927976698888238) (lf 999900278654992440) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 9372026969911710318676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584161841) (lf 6789068428839538032652) (lf 7584161841) (lf 7584161841))) (node (node (lf 12550627475) (lf 8926461998) (lf 8191075029336124031002) (lf 12550627475)) (node (lf 8120639543) (lf 9371783757939645825076) (lf 8120639543) (lf 8120639543)) (node (lf 52232775720983) (lf 1022435872064864268) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 7969930265536739541004) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3490079) (lf 846754801445732366) (lf 1597575)) (node (lf 8412490009117514285188) (lf 119855828107354) (lf 8191210140623480274976) (lf 8412490009117514285188)) (node (lf 4228325409) (lf 918836586618650682) (lf 4228325409) (lf 4228325409)) (node (lf 14564335777) (lf 1022425977802244128) (lf 14564335777) (lf 14564335777))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 6936804515414115024916) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 9371783753541599313964) (lf 7674692308155511570480) (lf 130304812916909)) (node (lf 5436416069) (lf 1035944469373550670) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 124807186972732) (lf 614443) (lf 614443))) (node (node (lf 10182981044251920580612) (lf 3424627) (lf 7010555464011580047382) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 125351037091886) (lf 936852082760745020) (lf 93091568025196665124454420)) (node (lf 16174948557) (lf 1144031961552978006) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 675616916093714444) (lf 974899) (lf 974899))) (node (node (lf 846764701211852940) (lf 918834388602028086) (lf 7010609509406131847194) (lf 846764701211852940)) (node (lf 34638576115755) (lf 8855392017465150701620) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 1022421578547707918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 5903633721598635327502) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1105927) (lf 3457325) (lf 891790797719519246) (lf 1105927)) (node (lf 8486322021408760414342) (lf 126452897874022) (lf 6789149506826970382372) (lf 8486322021408760414342)) (node (lf 97322144410151951708749891) (lf 981886981401952314) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971973) (lf 1022413883576811558) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5301739535) (lf 3408215) (lf 7674701299961603538964) (lf 5301739535)) (node (lf 91276186993368266130636814) (lf 8855392013067104190508) (lf 8191291214212866113584) (lf 91276186993368266130636814)) (node (lf 13758980291) (lf 1035953265466703950) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 124807723941956) (lf 7584194661) (lf 7584194661))) (node (node (lf 963853893275631750) (lf 3383707) (lf 7674692293861860409366) (lf 963853893275631750)) (node (lf 1499191) (lf 119855089664046) (lf 7674737355146901635140) (lf 1499191)) (node (lf 14698602707) (lf 1080989262948466788) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 738667311682322444) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 102263642095674) (lf 936833391868379162) (lf 1812127759)) (node (lf 1548349) (lf 1035926878664048692) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 846758100450377748) (lf 14564384969) (lf 14564384969)) (node (lf 140203773386943) (lf 6789095451536813932558) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598057) (lf 3473719) (lf 7969669061156398088212) (lf 598057)) (node (lf 12416524455) (lf 8322482183) (lf 936838888621211684) (lf 12416524455)) (node (lf 117111747289283) (lf 7896161338824648720460) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427989127239) (lf 1022425978875985968) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5436088337) (lf 3539291) (lf 6493947550754970746902) (lf 5436088337)) (node (lf 132503030833321) (lf 1080958476891324460) (lf 855785090444673080) (lf 132503030833321)) (node (lf 100344827885064449117683724) (lf 8486484175180238897236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 5460875833932270125068) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 94566053412869) (lf 8191246163922941165590) (lf 10805780631)) (node (lf 135802102669463) (lf 7896026217641687826484) (lf 999917870841036888) (lf 135802102669463)) (node (lf 119311307530437) (lf 1022395190134030348) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443547861) (lf 7231970430594467725324) (lf 16443547861) (lf 16443547861))) (node (node (lf 270353) (lf 1144026464598868044) (lf 8191102054232423186464) (lf 270353)) (node (lf 1564735) (lf 918834387863830582) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 828744801452490774) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 720654012684435470) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286731) (lf 3162383) (lf 6936804512115580141582) (lf 286731)) (node (lf 88255274414894044227608580) (lf 1026938371845161046) (lf 7231970441589584003104) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 1026920778920919094) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418639) (lf 1022431474957811738) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2885787659) (lf 3342661) (lf 738671708923527188) (lf 2885787659)) (node (lf 33538124849165) (lf 810742496161595436) (lf 855775194840023078) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 9371972922318135263308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 138001058168888) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3309929) (lf 8191075027137100775446) (lf 10403094675)) (node (lf 12550824099) (lf 102259816349742) (lf 7674701321951836094524) (lf 12550824099)) (node (lf 1712209) (lf 8855419057754612645974) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 8191020978444014092300) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 139647037456430) (lf 6789194537325686030362) (lf 14698373275)) (node (lf 101717107974313) (lf 954862082686828596) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 1022398488803180558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 999876089399181324) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7305766415188206534670) (lf 1335443)) (node (lf 1368103) (lf 1035953267681312868) (lf 882793494069411872) (lf 1368103)) (node (lf 516129) (lf 1026922976333381690) (lf 516129) (lf 516129)) (node (lf 14899871904) (lf 1022439171941974048) (lf 14899871904) (lf 14899871904))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 7969822183543728963604) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 8043699245025388494892) (lf 7674701315354766327856) (lf 130303739076749)) (node (lf 7047094345) (lf 1144030862041055310) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 124807187071036) (lf 1941707) (lf 1941707))) (node (node (lf 14295408787) (lf 3252619) (lf 8191147084731138834454) (lf 14295408787)) (node (lf 99517816152213) (lf 8322138158) (lf 8191327249606954909756) (lf 99517816152213)) (node (lf 16174948497) (lf 8855473103149164445786) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 693631314603229196) (lf 679987) (lf 679987))) (node (node (lf 103364428988556) (lf 100064484589622) (lf 8191201130125690634266) (lf 103364428988556)) (node (lf 94905178115550791936065562) (lf 963869284357554228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 1022431474152505358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566557) (lf 6789077437138304417806) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 581639) (lf 3440943) (lf 972855591012335630) (lf 581639)) (node (lf 2751782949) (lf 1144040758250029158) (lf 792723700545093668) (lf 2751782949)) (node (lf 13624729795) (lf 1035930176930496570) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 79174434898054) (lf 3539287) (lf 882786897804951572) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 8855401020266358947884) (lf 7010609525898806263864) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 126451891093582) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 1022439174492110918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 3506559) (lf 846759200297549846) (lf 1253401)) (node (lf 34638307581975) (lf 126451891093550) (lf 7969930296323065118788) (lf 34638307581975)) (node (lf 14698569875) (lf 1144039658134405220) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 7969786150348663422988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375563279) (lf 112159246368844) (lf 999883786651680794) (lf 6375563279)) (node (lf 33539064504365) (lf 98964368982068) (lf 33539064504365) (lf 33539064504365)) (node (lf 977398781112287384) (lf 1022424877485293588) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1148555359906676926) (lf 7674539167076483022862) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384583) (lf 3277113) (lf 7231817312605183361044) (lf 1384583)) (node (lf 1400875) (lf 139647037456504) (lf 90166933553188) (lf 1400875)) (node (lf 125907840344261) (lf 954875279242330188) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 124806381764656) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456911) (lf 3318163) (lf 7231817313704694988822) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1144008871808827436) (lf 7969876246530466807864) (lf 1080961228892078224)) (node (lf 1062963875027697860) (lf 9371927890719907987540) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 6051171644292049518604) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 1144008871808172037) (lf 972859989058846742) (lf 12416393365)) (node (lf 105015642742935) (lf 819754096281436212) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 1022405085738827788) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 846753702739410956) (lf 2023543) (lf 2023543))) (node (node (lf 2885984291) (lf 131950321729614) (lf 7010555469509138186272) (lf 2885984291)) (node (lf 8523341883) (lf 1080963973643878454) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 1022424877619511318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 8191093037137563779086) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7969822180245194080270) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 117655797940229) (lf 846764697050382368) (lf 99517413499043)) (node (lf 139650796044470) (lf 1080963974181027894) (lf 139650796044470) (lf 139650796044470)) (node (lf 14967070935) (lf 1022407286104293408) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403029131) (lf 3260743) (lf 6789194534027151147028) (lf 10403029131)) (node (lf 97318390292621) (lf 810742499248603180) (lf 7010591507102250238000) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 9371981929517390020684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1022424880169648188) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3441003) (lf 738672808435154966) (lf 12013723795)) (node (lf 29140480991253) (lf 102262903357486) (lf 7674728343549600366652) (lf 29140480991253)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 6124994649384040972300) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684894363) (lf 98964099989509) (lf 792718203792261146) (lf 12684894363)) (node (lf 101717040857240) (lf 1080962874132250676) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441748119) (lf 1022405085873045518) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032793) (lf 6493920524759159963662) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 106501) (lf 3309861) (lf 8191210130727875624974) (lf 106501)) (node (lf 88858040197222780681601030) (lf 125353252028516) (lf 891800694129475616) (lf 88858040197222780681601030)) (node (lf 4094042145) (lf 954865383637680186) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 846766896543399972) (lf 843875) (lf 843875))) (node (node (lf 11610988683) (lf 3260753) (lf 7231970434992514236436) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 918828890305691692) (lf 7674728336952530599984) (lf 8707709976289488486540)) (node (lf 14564270279) (lf 117655797940302) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 104460249169982) (lf 1958059) (lf 1958059))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7305739397988488773654) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 1144030862041055278) (lf 7969876249829001691198) (lf 134702591025317)) (node (lf 6107603027) (lf 1080983765658763354) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 6936696424625011425292) (lf 2007267) (lf 2007267))) (node (node (lf 4228128795) (lf 1144014369970962486) (lf 855768597770256410) (lf 4228128795)) (node (lf 103916399648923) (lf 9371927873127721943092) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882133) (lf 124804100063246) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389369917) (lf 7305586271203111387150) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1630343) (lf 3244337) (lf 5682272796012252938260) (lf 1630343)) (node (lf 3288670245) (lf 131950456012912) (lf 7674674287159932289060) (lf 3288670245)) (node (lf 1613893) (lf 9372026955618059157562) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 1022435873809694758) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1140973581) (lf 3277145) (lf 936830092528189460) (lf 1140973581)) (node (lf 3288719401) (lf 981879284820557868) (lf 7969840217733447778360) (lf 3288719401)) (node (lf 51132727140421) (lf 8322482254) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 1022439175163199568) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 810742499852582956) (lf 7969849206241004863510) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 1144046255204073518) (lf 936857580318883910) (lf 93696104730988573316399126)) (node (lf 51133264076869) (lf 1144040757646000230) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131093) (lf 7010591487311040937996) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375858199) (lf 1035940073541779532) (lf 6936714450018637217824) (lf 6375858199)) (node (lf 8389107765) (lf 837769591484006454) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 124804502618132) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040509) (lf 6789122473134578204686) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1384581) (lf 3440955) (lf 8191048004439824875540) (lf 1384581)) (node (lf 3959775267) (lf 139647037456508) (lf 792724800862027814) (lf 3959775267)) (node (lf 8412634141899923931268) (lf 8855401037858544992332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 1022421581366280248) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940557) (lf 3424613) (lf 693636812966674454) (lf 14026940557)) (node (lf 1466419) (lf 98964099989550) (lf 7969885253729721565240) (lf 1466419)) (node (lf 1062962225558880396) (lf 1026937271595335764) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 7305550241306580729868) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 102263641554990) (lf 999881587628425238) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 837768491972378676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 1022418279878557708) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 7674728317161321299980) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 9060679758) (lf 7969786161343779700768) (lf 12013854883)) (node (lf 516143) (lf 954863184882860086) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 124804636835862) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 7305658328797149446158) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 7010609502809062080526) (lf 1597573)) (node (lf 125905692598437) (lf 1035947770123173978) (lf 7305766425083811184672) (lf 125905692598437)) (node (lf 4228358193) (lf 1144014369366933558) (lf 4228358193) (lf 4228358193)) (node (lf 139652943790294) (lf 846764697520144416) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 11476787339) (lf 3440973) (lf 7969786154746709934100) (lf 11476787339)) (node (lf 103915728511141) (lf 837764093925867564) (lf 8191183127821809025072) (lf 103915728511141)) (node (lf 4899528773) (lf 112158508515404) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 1022431477239513148) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7010510428015306260502) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 112158508154926) (lf 882808888037507132) (lf 33538661720085)) (node (lf 12396716465226540187664) (lf 1035945570361720918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 7010438364923710062604) (lf 958547) (lf 958547))) (node (node (lf 10805747853) (lf 98965107212340) (lf 7969822186842263846938) (lf 10805747853)) (node (lf 1531963) (lf 7896161325630509187124) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1022418280012775438) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 7969660050658608447502) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1155205) (lf 3309863) (lf 7969876223440722624526) (lf 1155205)) (node (lf 127005875314855) (lf 1080990363332509798) (lf 972865487422292000) (lf 127005875314855)) (node (lf 466993) (lf 963872582892437562) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 1022431475628900388) (lf 1892579) (lf 1892579))) (node (node (lf 13758734477) (lf 3424597) (lf 8191201126827155750932) (lf 13758734477)) (node (lf 26941189316623) (lf 1080958476085739564) (lf 8191246178216592326704) (lf 26941189316623)) (node (lf 1663051) (lf 1080983764853276750) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1022431477776384068) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 3441021) (lf 8191183113528157863958) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 117656066375726) (lf 936853183077679166) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 8855473108646722584676) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 720652913172807692) (lf 2023635) (lf 2023635))) (node (node (lf 6375612439) (lf 1080966174076698682) (lf 7969876230037792391194) (lf 6375612439)) (node (lf 9224227824150620029082) (lf 1026919679409291316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601495359512) (lf 1022407285298987028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 8191029986742780477454) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3473717) (lf 6936651393026784149524) (lf 335889)) (node (lf 7046832169) (lf 131950456045680) (lf 7674692301558441803812) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 1080976068271784012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 846773493613166640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3391835) (lf 972858890352525332) (lf 2214731789)) (node (lf 62125695672337) (lf 1026915281362780204) (lf 7231979461982978293816) (lf 62125695672337)) (node (lf 51132458639373) (lf 8412679184486756958292) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 124809066119256) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 963864887317676076) (lf 7674728322658879438870) (lf 3825475609)) (node (lf 105015777091735) (lf 6863008549512073887796) (lf 999907975907491910) (lf 105015777091735)) (node (lf 51132995510293) (lf 1144046255204171888) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 828739303424589836) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844475918) (lf 112159246712908) (lf 6494001599448057430048) (lf 10551960982613844475918)) (node (lf 12685107381) (lf 837769594571014198) (lf 12685107381) (lf 12685107381)) (node (lf 104576584816600607743361050) (lf 1022405086409916438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389599345) (lf 7674566188674247294990) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1646737) (lf 3350935) (lf 6936696429023057936404) (lf 1646737)) (node (lf 11611234443) (lf 963864884029014060) (lf 828753597075750950) (lf 11611234443)) (node (lf 1630279) (lf 8855419052257054507084) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1022431476971077688) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7674638256168252850316) (lf 3408231) (lf 6789122477532624715798) (lf 7674638256168252850316)) (node (lf 3691405347) (lf 918834384642424878) (lf 8191291218610912624696) (lf 3691405347)) (node (lf 61029271347279) (lf 1035944470850093140) (lf 61029271347279) (lf 61029271347279)) (node (lf 1974385) (lf 639588119879991308) (lf 1974385) (lf 1974385))) (node (node (lf 6107127819) (lf 119855827861550) (lf 7010483408616565243930) (lf 6107127819)) (node (lf 9076653868811560468630) (lf 8412553066105004310580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070629994644) (lf 882782499422896140) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798679) (lf 882782499758440460) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078370853) (lf 1026937272333533268) (lf 6936804522011184791584) (lf 29140078370853)) (node (lf 4228341815) (lf 963870383869182006) (lf 4228341815) (lf 4228341815)) (node (lf 1567320846287667276) (lf 1022407285701640218) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3293449) (lf 6936768483318561112078) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 792711605917188110) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1144030862041055237) (lf 8191183119025716002848) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 981884782647132214) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451407) (lf 1022420479841370138) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1138699) (lf 3227973) (lf 6493992585651732906004) (lf 1138699)) (node (lf 33538393350181) (lf 1144008871808188460) (lf 7305766428382346068006) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 8855464088253328293964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 999900278990553144) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 3211625) (lf 7674566193072293806102) (lf 1812127763)) (node (lf 12550856883) (lf 100063611633710) (lf 101162049830968) (lf 12550856883)) (node (lf 100949364644900102929465358) (lf 116556555026516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 9060679726) (lf 720660609754202138) (lf 14698111123)) (node (lf 3825639465) (lf 918833288083767348) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 124803965747212) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 8191291194421656813580) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3522847) (lf 8191201123528620867598) (lf 1204363)) (node (lf 8412526037914533249156) (lf 119855693922394) (lf 855771897110446112) (lf 8412526037914533249156)) (node (lf 516153) (lf 918836586887086138) (lf 516153) (lf 516153)) (node (lf 14899937488) (lf 1022431475360464928) (lf 14899937488) (lf 14899937488))) (node (node (lf 1155085) (lf 3440975) (lf 7010591491709087449108) (lf 1155085)) (node (lf 130304007577741) (lf 918828887218683948) (lf 7969840213335401267248) (lf 130304007577741)) (node (lf 5973286981) (lf 1080980466318344270) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 999902478013808700) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645083369476) (lf 3473779) (lf 7674638250666331865110) (lf 10182981059645083369476)) (node (lf 103916265447603) (lf 126450682937390) (lf 8191291220809935880252) (lf 103916265447603)) (node (lf 14027432081) (lf 1144031961553010774) (lf 14027432081) (lf 14027432081)) (node (lf 1007699) (lf 8191029985643268849676) (lf 1007699) (lf 1007699))) (node (node (lf 87971266199692) (lf 963870384875814966) (lf 7305757414586021543962) (lf 87971266199692)) (node (lf 94905178124558541550665770) (lf 954862085102796852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191327264458147414166) (lf 882783598934523918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211)))) (node (node (node (lf 122887) (lf 3522861) (lf 8191246159524894654478) (lf 122887)) (node (lf 1035927981128999046) (lf 126452159528965) (lf 7674593222366639472676) (lf 1035927981128999046)) (node (lf 13356277955) (lf 981886981670387770) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 1022418281623388198) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5301985295) (lf 3424599) (lf 7969849205141493235732) (lf 5301985295)) (node (lf 91277957943850287122169894) (lf 954857687056285740) (lf 936845486496284720) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 125352379449422) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7969840199041750106134) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 125352379449390) (lf 891820484533469252) (lf 34638441930791)) (node (lf 14430134467) (lf 1080989263216902244) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 747674510937079820) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 1144016568389681157) (lf 972862188082102298) (lf 4228079639)) (node (lf 4094124085) (lf 9371981916323250487348) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1022420479438716948) (lf 14564384921) (lf 14564384921)) (node (lf 1148555360443678942) (lf 6936669404126758780942) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 79791760605869320014184452) (lf 3506487) (lf 675621314140225556) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 9060712568) (lf 8191291207615796346916) (lf 11879653541)) (node (lf 125907840311491) (lf 8412670172889455689804) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1022431476434206768) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3195229) (lf 6789095455934860443670) (lf 5436219409)) (node (lf 132503030833297) (lf 9372026947921477763116) (lf 8191210153817619808312) (lf 132503030833297)) (node (lf 100344827939107644646129676) (lf 8855419056655101018196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 5534662810227242549260) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393367) (lf 94566926450732) (lf 936831192039817238) (lf 12416393367)) (node (lf 105015642841255) (lf 8043600170231632674868) (lf 118754235875416) (lf 105015642841255)) (node (lf 119311307530389) (lf 1022398488668962828) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547829) (lf 7969840193544191967244) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319065) (lf 117656804573262) (lf 747685506053357600) (lf 1319065)) (node (lf 4228341815) (lf 9371864823832450269238) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967331868826) (lf 846759199962005526) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 6493992582353198022670) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 7010591488410552565774) (lf 548875)) (node (lf 95119098552483) (lf 1035945571099918422) (lf 7305757417884556427296) (lf 95119098552483)) (node (lf 140200551866551) (lf 1035927977907241014) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376054863) (lf 1022435873004388378) (lf 6376054863) (lf 6376054863))) (node (node (lf 5033271307) (lf 3162439) (lf 738671709728833556) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 7822230229749414133804) (lf 7674728331454972461094) (lf 90673421238059478307651620)) (node (lf 127008023044291) (lf 8855473095452583051340) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 855787289937690684) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3342697) (lf 720658410730946582) (lf 12013707411)) (node (lf 12550824083) (lf 981886979388424238) (lf 7969849227131725791292) (lf 12550824083)) (node (lf 44535523156041) (lf 981902374564741206) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124990160) (lf 666609717644263436) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 981886983751221386) (lf 98965106835508) (lf 7010555466210603302938) (lf 981886983751221386)) (node (lf 101717107974297) (lf 981883680853704756) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 675618016075104270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147497) (lf 5534689832924518449166) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597587) (lf 3195173) (lf 7674701296663068655630) (lf 1597587)) (node (lf 30239724216359) (lf 1080989263820882020) (lf 882793494874718240) (lf 30239724216359)) (node (lf 4094107697) (lf 1080966172667134010) (lf 4094107697) (lf 4094107697)) (node (lf 14497218720) (lf 124805308022816) (lf 14497218720) (lf 14497218720))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 828743701471100948) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 8486421102795223040044) (lf 7969849220534656024624) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 1026938369496236110) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1022424880303865918) (lf 1941675) (lf 1941675))) (node (node (lf 12147957909) (lf 3375481) (lf 792716004769005590) (lf 12147957909)) (node (lf 103916265447589) (lf 1080980466318344238) (lf 972880880585080892) (lf 103916265447589)) (node (lf 1080978823225868432) (lf 1035947769116541018) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 8191048000041778364428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364831641740) (lf 100064618807350) (lf 846761399320805402) (lf 103364831641740)) (node (lf 94905178124557991190806554) (lf 963869284625989684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 1022435872199081998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566525) (lf 6936651389728249266190) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1171591) (lf 3457327) (lf 999877188910809102) (lf 1171591)) (node (lf 3288670247) (lf 131949449314309) (lf 792723701350400036) (lf 3288670247)) (node (lf 14161600707) (lf 1035930177198932026) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1022424878693253158) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9664848006) (lf 3178841) (lf 7969885233938512265236) (lf 9664848006)) (node (lf 1450033) (lf 963864886311043116) (lf 7231970454783723536440) (lf 1450033)) (node (lf 981896882577490058) (lf 126452159529038) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 124807858159686) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 3539327) (lf 7231979443291280621590) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 126452159529006) (lf 8191291225207982391364) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 1080990362460094566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 792710506405560332) (lf 2007157) (lf 2007157))) (node (node (lf 6375858203) (lf 963882479503720524) (lf 6125057710773940551712) (lf 6375858203)) (node (lf 68723570860085) (lf 1144013269855305780) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 1022425976996937748) (lf 1794139) (lf 1794139)) (node (lf 9408965512754617893054) (lf 693632414114856974) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3309881) (lf 7674539170375017906196) (lf 1646727)) (node (lf 3154485291) (lf 139646433460229) (lf 6789194543922755797030) (lf 3154485291)) (node (lf 125908377215173) (lf 954875279510765644) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 846777891659677752) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940559) (lf 3514795) (lf 7674539171474529533974) (lf 14026940559)) (node (lf 131953275011216) (lf 819754091852234798) (lf 882806688208945208) (lf 131953275011216)) (node (lf 936861435992506508) (lf 8486529211176512684116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 6493893502061884063756) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 1144008872278605868) (lf 972859989864153110) (lf 14563877013)) (node (lf 135802505322647) (lf 819754096549871668) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771093) (lf 1022407284762116108) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 855760901188861964) (lf 8523817079) (lf 8523817079))) (node (node (lf 87650737709102135901454371) (lf 131950455947342) (lf 7231916398394055458848) (lf 87650737709102135901454371)) (node (lf 4228309039) (lf 100063611830326) (lf 4228309039) (lf 4228309039)) (node (lf 51133398294605) (lf 1022425977131155478) (lf 51133398294605) (lf 51133398294605)) (node (lf 3514795) (lf 738668411193950222) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 828740402936217614) (lf 1138821)) (node (lf 125905692565667) (lf 117656804851798) (lf 8191201133424225517600) (lf 125905692565667)) (node (lf 17047216314) (lf 1080963974449463350) (lf 17047216314) (lf 17047216314)) (node (lf 17114587355) (lf 1022408385615937568) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476770955) (lf 3293511) (lf 6936768486617095995412) (lf 11476770955)) (node (lf 103915460059301) (lf 9371756731943835041836) (lf 7231952435987167510576) (lf 103915460059301)) (node (lf 1035945575462789254) (lf 1080976068808933452) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893027) (lf 891816086956720188) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 3457387) (lf 738672809240461334) (lf 14161207443)) (node (lf 33538930286629) (lf 1144016568389681198) (lf 7969876248729490063420) (lf 33538930286629)) (node (lf 62127843418129) (lf 1026938370838528086) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124760752) (lf 6493929530858903093260) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094669) (lf 98964972961844) (lf 6936804518712649908250) (lf 10403094669)) (node (lf 833265998702641304) (lf 98964100202548) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881991) (lf 1022407284896333838) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032761) (lf 7010429358823966933006) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 172037) (lf 3162407) (lf 855762001505796110) (lf 172037)) (node (lf 88859811120682653817520134) (lf 125353386246244) (lf 936836689597956128) (lf 88859811120682653817520134)) (node (lf 499761) (lf 954865383906115642) (lf 499761) (lf 499761)) (node (lf 811075) (lf 1022420480512458788) (lf 811075) (lf 811075))) (node (node (lf 13758472331) (lf 3293521) (lf 7674692292762348781588) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 882802290162434096) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 117656066375758) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 124807321288766) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 3375485) (lf 7674674279463350894614) (lf 1237015)) (node (lf 134702591025301) (lf 1035945568885194798) (lf 882809986743828542) (lf 134702591025301)) (node (lf 6107619411) (lf 119855089909850) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251))) (node (node (lf 6375612443) (lf 918836587625283642) (lf 8191210137324945391642) (lf 6375612443)) (node (lf 105015911276699) (lf 8486529193584326639668) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 1022399588717477908) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852565098911132447113276) (lf 7674521152677973508110) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3309873) (lf 5903633724897170210836) (lf 204807)) (node (lf 3825541157) (lf 131949717749765) (lf 828752497564123172) (lf 3825541157)) (node (lf 55530505150531) (lf 102262903865402) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 124805710577702) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2214731791) (lf 3293529) (lf 8191291198819703324692) (lf 2214731791)) (node (lf 7583703087) (lf 981879285088993324) (lf 846777891189915704) (lf 7583703087)) (node (lf 44535388872717) (lf 139646433427534) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 124808529248336) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 810742499986800684) (lf 855766398747000854) (lf 2214797333)) (node (lf 105015777091763) (lf 8322482222) (lf 936857581124190278) (lf 105015777091763)) (node (lf 64327672078421) (lf 1144040757646032998) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121131061) (lf 7231952416195958210572) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858191) (lf 1080976069681348684) (lf 7674584212968361459744) (lf 6375858191)) (node (lf 8389107757) (lf 7896044233139708969014) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961290) (lf 124804502716436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817073) (lf 6936696425724523053070) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646725) (lf 3473723) (lf 6051252713483388846100) (lf 1646725)) (node (lf 3959775243) (lf 810742494416715820) (lf 6936804525309719674918) (lf 3959775243)) (node (lf 8412670170696942895236) (lf 963882478497087564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1022424879901212728) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3457381) (lf 6051252714582900473878) (lf 11879587985)) (node (lf 3691421747) (lf 98964368425006) (lf 891813887463702584) (lf 3691421747)) (node (lf 1062963875027648652) (lf 9371972926716181774420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194343) (lf 7674485122781442850828) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 112159246352430) (lf 6493974574551758274586) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 7822257255745224917044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 846753702403866636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 8926494798) (lf 792721501521838112) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 9371900852629469298742) (lf 8523341871) (lf 8523341871)) (node (lf 1567303803656110156) (lf 1022439171270885398) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3211529) (lf 747675609643401230) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 7305757407988951777294) (lf 1138823)) (node (lf 125906229469349) (lf 1080983766262743130) (lf 7674701306558673305632) (lf 125906229469349)) (node (lf 4228358177) (lf 1144014369366966326) (lf 4228358177) (lf 4228358177)) (node (lf 14967054545) (lf 1022420480244023328) (lf 14967054545) (lf 14967054545))) (node (node (lf 13624270987) (lf 3457357) (lf 792714904452071444) (lf 13624270987)) (node (lf 97318390243469) (lf 8855274919476792344620) (lf 828759095439196208) (lf 97318390243469)) (node (lf 5436416071) (lf 1144026463994839116) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 972880880249536572) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3482023) (lf 7305658333195195957270) (lf 1220629)) (node (lf 64324987297813) (lf 1144026463994478638) (lf 7969885255928744820796) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 1080981566367072342) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 7231799293808627335180) (lf 958515) (lf 958515))) (node (node (lf 12684894357) (lf 1144013269854748677) (lf 828747000005984282) (lf 12684894357)) (node (lf 34638710399003) (lf 8043735278220454035508) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415255) (lf 846754801915494414) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 666610816350584846) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1220741) (lf 3326247) (lf 882783598464761870) (lf 1220741)) (node (lf 127005875298467) (lf 1080990363466727526) (lf 999887084515459104) (lf 127005875298467)) (node (lf 466977) (lf 963872583160873018) (lf 466977) (lf 466977)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 846758100785922068) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 94566053691436) (lf 891809490222497840) (lf 34637904994319)) (node (lf 5302231115) (lf 119854821228622) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147))) (node (node (lf 118209782161559) (lf 3473789) (lf 828744801788035094) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 1035947767908483118) (lf 972881979291402302) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 1035953266674679908) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7231862344203410636812) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 102262634921989) (lf 882790195534528538) (lf 4228128783)) (node (lf 9224227824150619963546) (lf 9371972909123995729972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601361141784) (lf 1022408384810631188) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140204310388959) (lf 675618016410648590) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 598033) (lf 3522869) (lf 7010438369321756573716) (lf 598033)) (node (lf 7046897705) (lf 1144046255673950320) (lf 846766896073637924) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 112158239735884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3440987) (lf 999880487445692436) (lf 3288473613)) (node (lf 7583703081) (lf 8855473077860397006892) (lf 7305766438277950718008) (lf 7583703081)) (node (lf 59928551661581) (lf 8486466160781729382484) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 124809468690524) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 981879285827190828) (lf 7969876227838769135638) (lf 5972959257)) (node (lf 135802505339063) (lf 7527091336166825705524) (lf 999913472794525776) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 139646433460344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 8191183108030599725068) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613441822734) (lf 112158508154885) (lf 6789149504627947126816) (lf 10551960982613441822734)) (node (lf 12685107373) (lf 9371783759039157452854) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 1022407285433204758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024121) (lf 7969714093854136991758) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1384601) (lf 3547567) (lf 7674566191972782178324) (lf 1384601)) (node (lf 12550758563) (lf 981879282806931500) (lf 828753597881057318) (lf 12550758563)) (node (lf 56630687899719) (lf 981896877006602316) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3424615) (lf 6936696430122569564182) (lf 1204243)) (node (lf 12282405043) (lf 100060793061422) (lf 936849884542795832) (lf 12282405043)) (node (lf 52232238784527) (lf 9371981933915436531796) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856913489) (lf 5534689831825006821388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6107389979) (lf 126452897726510) (lf 7231844337501482516506) (lf 6107389979)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1022424876948422668) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 891789698207891468) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528357437477) (lf 1035944471588290644) (lf 7010591498306157215776) (lf 55528357437477)) (node (lf 69823216705591) (lf 963870384137617462) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1022408385213284378) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7010555459613533536270) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p37709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x531e261937ca98b00fc01e81a6a48b0e041199244a70b09cc9c254c3a1fa3f540e2917885270a4c36054c18dee1c42a5fc40f293922a648f88a8a97b185c0c754bb85f20c82a5cc7a504e60fec1d354b7870249e2a5ad4492959528601e8041294152ce01f804129630c041ee8340a7e309c41e493f0a95f0f84174549985a25262a56c2f707020d3aa55c6b50e2952a64278876a94b010c01e94a4a7374e6c39753ff8dde1dfc11993ff059521264a28848a94f093472c5489a912019aa52c52509ed528e03394890165528613d949f87be0adaa4ec6f90f9149ee01e80410e221ad415952458082010c922927f0c9249eaa4dc6f70ce5526613782c691ff23fc49888a6a92f0c1c1ba48f7923e23da3fcc92d0ff2019aa4ac51d28d351a4033546f80ce51bc102549391ea24c449e549182ce021240dc9331035523e13993f4a8ef05c4a3b49239276248c397548d91a2204649a8810a917019c055948990061fdaa43c58b0a02279aa42c3ed07d22d6aa41c2f905f62dbaa40c93110c5249649889250e5d2036499880ca7f31df42c693f90cd151fe2f78ca0a8fb22c4401c935100551ee20b8374a8c351ec3019460a8f734443068cc0a8f305cca3bc0f7010951d61358710a8e703e4042547181720ad25bec3d507962df2a37c82f0fed51b62df87fb80ce1fec46a546b80ce147ca34d4690ff1234e4699469925a22ca418c92d1061519e0778084a8cb14b4042546382ea0212a30c607196d517e292870ea8bb09c41e883aaa8b70eac43d85dea8b3151422784908afb0df41ba811302ce05122bac5750e6e15f2a2bc44f088e15ca9c0c3df27015156187830d098921ee43d887f11c9514e3d387830df61f221aac78106a9231e49888c6a8a314fc2f2544f91de22aaa26c0fb0109512e43f887aa8932194480c91f12014fce35393f310ed511e16882c8a88b4e6449b53f18f4a0f9c9f853a18f4a0fac0bf944307521a949d0544387d64dea451c94511454fee31a93faa88303b4066543f8d6e1d1c2f5435582760d52a1ec4830cd111962328032a87709ac1cd5439860e1062a1bc4c3172d5026263853f0bd54dde3d5937507824ddc186830f281150d63fd8066a6eb1eac35f827f05024dd2437c8ed10dd50ce29b858ea84b1704a1247f38fe62102a18c6d90e1d245e48b86a6a85f1be43e3542d8906411aa15c7d5179d501e3d5874b061a0c3ca0385ec92731eac49c85e6a8531eac0c685e90bce1afc49cc74b07851fb63f68938a84f1b6c29284f2a82f505c46354258a7a16a2a11c7390e9615daa0fc6e1283d508613d83df283f02f415a48db928a236aa0ec6f90f99506e063904ea833044c0a542ef8a82150c01942eb85de01ec17545ad8276101c119911c8b4f16b439e85a6a82f24c44a4466d8c6a19b2a0ac7850f8d504e31e8641048524463f989110d4d244e35382c7122624ec42554118d4e24dc4a2891091c7098c17447ef8fde238aa07c5cb0109503605e82b6a81724ec46e5409899a501e2658032898b13242628032a72f4e5c46e54058146114408d8032a80718fc3208032913f247c44f54018a6a17bc2eb48538c761b7c9dc47f18fe2214a9ffc66b109a4ff649888fe85a709bc16982c6872b0e5435353fb890619b29fcc901123e23229fbc609172d4fd635388e127e7247c48b53f185f60e9a9f7c27305f60eba9f6c16902854fae299858ca7d3236c4a2889aa5971c2438192caa7cf0344067809b01d603b48f691250362463a9f2c8db128a24da427c91f109d4f8e3d0827308060b343de93e1909e247c4a553df81a2033c013807902894f7608581348483014c12047fb923a1fea9edc44709254f66020826103e2089a1a1c35d07210ce619c873906854f5e029826304814f562a285e6a7a70444087874ca7a30c041dd53cf82861e340a253cd896614ba7efc15d02c23f7a9e5c73f0e9616922ccc6230e29164e2c985990e994f269e491e904be47ea9e4c25b04ba48229e3c03f02da0212337c63d0cde1b029e2c1f104494f0602a93c0a787014c13c8242a77f4efc91784a5247148a69149235093a48ba914c4a3095248a29e0c44d09214efe25684a924554ef69b88497277712c425984eca7731eac13d86c0a39f473c8f3824d23b5473e1298259239d4ede0298265010941f60cb819b20f94ed62f186c0a767131c36053b18e0a1c2491c53af8c7a1e9c3c1874ca75b06440ca8340a75706740d08340905f24d441753a984c249629d3c05304c6091a447c933111d4e9629080848e3f1e7c38e85db0752236c38f87f3126e1eda38ec79f10e221e43f987ef126e238c2ec85db0e3a1a6c3db53a38802031c0ed53a18e5a1772205c7a10ef6102c3de539fa73a1edc49b87f310e224841d386a30e5d4e7634b869d0e5e0e9c9cdc925126221d29ccc94510e14e5e3f68946a6e74dcc2f653838c661d843679382a72b0c041a046558c7619529c9c78d0e994e460fc82cf051d4e3e3d484c70bd54e3609981a8a71705fc1d75389827607629c3c94710e724ec439538585f20e9a9c1c2030c9d4e0613d83bea6ff05fc13985d90e5a0eba1cac93b12250e4e1ca807f07254df63d185350be2175a9bdc7a302fe0eaa9bcc7ef12994dde2f5874b07814dd62f593738a9615340195371889a12629b7c7870f9d4db603c807f05e5) (ReplayFast.packedGroup 6 0x1edaa92c53f08e215ca40dc13d10361faaa91c7650ca9548604d9440aa3f026c066551d8c5603e4297551b898209c483e551985f20ebaa8bc64b0abe545646088f8aa271b743b284710ca9544607780cea97f130ca5f937caa1f22a447053698f2e4da2a86c5370be6540e26085d6a9ff1acc3e354bf91c222a428354a3aa06305aa3bc2670455517629a945b8986175aa1ec55f281b22f446f5401805e050a9ffc11302854fe62d385a50a92050a9f7c6150a8a17929f1c4590c954f7e36587b6a77b09cc1d7539f914e231c2c6539d81da033a9c5c26f11e94e162238494a6ff1f943f5490b8982242a9b9c04d29fd45fe01a94a2a0fb1e94a2d494588024dfa49dc79f273d032e02780ca926b18d49fc457da2fe15f2499c7a926e51a6634c939c926318d49ff492d8efa50f2495c6f327c524a602a93bc924f1e949c549218f4e52fa48fc7a527092476135947692371e94a2e434382ce0d0a169c6e905a5246602893de922f1b84a06490f87f64fba485c7a3280124260c9907c87571e941d5464b8c66192a091c037024519a631a8668841700e410542078072081a104c0390411081601c820488bb00ec22e445b8076116a22fc03b08bd02be01a80ae816300d405840ab806a02aa056c035015902ce01a80b2827b012409e40c9808e032211bc04b046d08d60258234825300dc094446180761182106c039041908e60258238824f00dc0934125806e0492243c04d090d12260268488890b0134242448d809a1232245c04d0915210e49d884291e724ec479482b928a20aa222c94508891ff64a287fc918725144614015923a0052444c91d111120ce48e8832900f247440348ef923a242a45ac91d1169225648e88948fd324b43f44893925a2422443c92d110d20ee496883a902724b4409487f925a224a434c87f10d1217e43f885e908f21fc423482790fe209a465c8ef1195230647788c0914323bc450482591de209247ac91f122d07be48f81ee90b724c442d48bd926222f2475c93111e921f643e88ea911b21f4446490d90fa243a46cc87d11b122e643e88b8913321f444c48ed91da243242bc8ed10ad20f6476883c906b23b441a47e7926a1f9a473c93511cd221649a88848fcb24cc3f24837926620da397c92b0e5d2456494872e9103249c397482b92421cba353c91b0d4d20a648c86a68fff24543534445910211120f7c82b03dd1ff641481ee80cf1ffc03347f78ffa019a3fac7f700cd1fae3fa8066802b1fac00a47e98fd200523f3c7e70029542e22c86cd0ebe139c05382b72a1307e43275507928e237649d88dd0bbd0e9e3d283a6875f1e941d743a98f4a0ea21d6c7a507591ede3cf87b68f7b1e843de45db8f46176a2efc7a30bbd175e3d185d68bb31e8c2ec45dd8f461772326c6330c99193e319864ea9c30154a7054cb8c7e532a9f6c05127d952763d3949ca883013ca20549b8c7a526aa10c6e12841529636c94a4a8b30154a2c53818f564e02a0ec7a7283950be3d3942ea82b1e9ca0a53cf80a24f3aa82c26104814f7601f93dca7b701549ed541980a250629eac7a927a94f463d593d0a78b09849e253a984ca4ea2121c0530485091602982448493014c124449580aa125224cc0550931124e02a849289230154248449780aa125a9b8c05526e11f2e3d387ca8f931e9c3e447cd8f4e1f323e3c7a70f8d1f3e3d387cea6df1e9c9b7424780a6091a112c041044917a63d485e88bcf1ea42f343c38f560f0a2f6c7a90bd917963d485e48bd71ea42f554518f5251420fbc64103ed114e31f845281a3013c06846778c7a19da0a2c0510289051e0288146829701440a5414980a20522067c04f019d033602780cc817f00f405f4135807e04d20a1c0510285195e31d86568cb718ec32d46758c7a19d2339c63d0ce519c631e867084470104111422b808208aa113c041044d08a6020822888eb010c23a4473808611ca23cc04308f111de021847688f7010c23d43bb8f560eea1dec7ab07790efe3d583be87831eac1e046598c76196232ec63b0cb9537e02794dea9bb1e7ca6e54d78f3e535aa04c7a92811431602090c4a87f1ea4a1f541380a6504a38ec17f0e3a4deaa81c7df18291f963f28014aa0352a416654ff893e5252a7cd4f929fb53ec38191f3200606cc8c854fba32a47ec0d9900aa9f34ec43828709209606cc8e240cb8196027404f86c0a9ef019c09188110fed53d63819126a9e753cc16b82db150953ce5a982d115c953c65ab82d71ab153be24a863f089e1d32a76c74d023a0292a75c6b9050209fc3a694e98a8e152401940a58d721adc0529402a5274a4c8fe843d23d54a4e21f84412525539e30b84cea9cb00bc01384cea9c7114426780270a9d4de60d781a9012a02fa455c7a10de2141c3de93791155537e07794dea9c3113424954df813e0332a6ec7a30f4a311aa6dc6130c2232daa6cc6cf04060a3aa6bc7a30f4234eaa6ac6330c6a3502a69c43f23ed53463bb87791a39533e9b5926b0c924d4aa66c27b07be064c15a54cb896a12e422950c580da008c11350c39f2e431427d90c2a2ff0144029837c9fb73f6c88181c522fd21c68c1910b038a3f82335c6350dde1dfc119866a8fe71fcc43854c98eb21b2c319879f11e2216449b864f064a15743db4863827624c4431835090bb2174422c91f1089)) (q (ReplayFast.packedGroup 6 0x1d2c2f0937507855bde3c287caadeb47cc90f842324015bce0b38148a80f17b42669406ade315142d253778bc24ddab77c6df0569579e3d595e6accf09e413e9666addb18549ea56eb84ce0ba2b74c6152ad55b9e18293d306815b9607d82e8a9770e24a5d56e3860e0eeab70c6f70e1d5b7e37c9414adbb1e542af565791ea220242fd65705ee217ab6dc8f711c15b6632584e32daf228447c56d58c2e1f1ab69c2f710555b464548502ad9f05fcb0256cd8f4e1e1cb65c2ff0e9955b63a596b72ada0f02b64c6150b495b1e15c82b5042a09f401956c58a7e5632b61c1330ae9542622a9508ab571b7cad556c1858208d2b5fc31b04095af608b81150e995aee01496b981d6033227bc1690b3a0512277c4f70d5a13bab5bc30d04fe0f02b48c49d08860494b48845aad6b00a40188475017e1d94b59c2172d631b7c32b56af800a02b2b56c03501c21faab55c0dd006a012408096a9ace21fd2b53c6af0d7e13cab52c33302695a8e3b3865cad43110c22d569f8df61f3a42bc7f710ae0b8ab4ec3f707d20fbc5ef569b88b622344055699810602041cc560380fe580ab4bd69102495a562639450ad271aa435984f28163200c0585691911a2062b47c6791a355a3613382b6ad17128c3fc568981060bc21bdc7870f950dce1bd873f06e521be0f5805b00ba20f44378835046e0e2c33d8208ad0f15942b5874cad0b0c0c1848396ac9b03a4b26568382321d32b40c0ef019959fe0808124acfb021c055480983e6089a032c06300be01941028835102e2024b3dc123001602aab3bc06300be00340089676acf30d941ac874c906320c440280aaacef02acb3ad607024959ce0818124ace32044092566f80c60194104966d025120b611b8837105959b641a8816acd70d2c0f58236acd31b7c36082990cad599e1828032accb02240645663812603a406656618e921cec1bc565f84ce089ab2ec7690266596e19e83412cb309a4112565785ee0e041905655a86a019c40f8899027a004c24256518f562a243d596512ca72e0c1e48a94aca31eacb27c3d3078e2a8ab26c093017d58be3af87610ea62e9ab16d62d2c5d592e29b853319d559269cd891eac8f1dd43b98bfeac8b0d7c1ad949aac87036406b91f2ac8305b4198839aac7f039406d8fd2ac7b093c11c48b791da22dab1dc16d068158e67648e550cce3b72b1bc559024958d61ae8148ac671fdc4768694ac6358b4574962f87962a82b16c3d70792315ab15c73f0e9616a2b14c27305914e162589384ac4f07ac1025625853e0892b11cdd7063a390a544c3d707960f5454456218f560c1c9c9561f84f60efab0ec1650291586e07580ceac331034b0bc6f30f7958560e28fd8ac27209c45655ff87e257fab08c2592869583e29995b4aa4f1d6ca93560d860e103caf595ecac170ef41df873f0d6a1f22b04c6cd2ba5581e4038814ac0b0be41e383a8ac0701e417856018982139aaffc13b0f0257daafec4352b3957ee070851f28fa02baafcc113028957de1c095f585ee0d42af9c3f504de5672af8c27b07be0eeaaf7c273288557b63c3840f0f9157ae35a83c2abd310443e455e7860e1d32af2c7690e99578e10187610c99578617b8924abbf0f3c48f55dd880209cc49355db8d3a1edaaecc0dd0165575e0bf83acabab080c19055a98da256a2ae9c4590c9d57461108340ab9f0f749e855a387ba568aac1c1332b0557363f687b6ab97099c17855c989861bd428555c78df619daae2c8690e5d570e06384bf059a1a9e3f886a6ab8353ac1e055bf8ece1952adec6a10bad569e3ae86d32b4d56ee0498032ab73031c49855b78de2102aadac13b0b1f16d42c755b38f021dd468f55b18da24f92ad7c4830b2156b60b18142ab57088432b55a98da62ac2a24d449069d569e1ec87b6ab4b18d43bf8924ab470c041de538b8dea4e2aad0c769026615e2acfc281077d567606386f50591566e1168676a86704eca19559982761e04a1955978986031c37a8506ab2b0bec1d4559382d20522588c40707fa2c42ac8c82711c9217e42f872e848f0994123558f8e621ce43e486b5077556363b481330aed562e2bb85752b131d9423a55878b82561629e8576ab071da419e558182e20e62abfc58726b555f61ed82b4aaf70c0419e554187be5502155c2ab0d8155e60b28142aa8714ccaa1557784421b7c32e5575879209c41d5546986021d3228dd4690a3555ce04e80d0aae309ec9e8556f84fe55b614082eeaad7131c2f25569889611caab3c7830df61f1aab2c6e1017a13caab1c7631249505ea0b858eaac323dc325555f88fa1632aaec4590ebe14cc2af88bb1186163423e8670aab706341e05525898e1b7423895250c3e13b2aacc53f0ae5555e0c69376aaab23044a05553888e1242232c133060611942bd55518ea614dc2da943caa9f1bec3c184b50ce1553637d87830ce1552e0f4862eaa9314f42b9554782264f3aaa2c45b111a019aaa1c5b50b1950f622c943ca08f031c823554184f60f02a9fc3dd078154f61358390aa77130c29b88fd1206502ca2788cb0bbe142c0e28590aa731cc439e8576aa6f163446388deaa6b094c3fc5533a7ca176aa98c09b01a154be33d93e38d9a4f8aa96c7990f2a4c229b4d369260550f62f7943d121554ae4a3940b121554a635985e4a7cb4f943db55278da6) (q (ReplayFast.packedGroup 6 0x51ac2bc92310c20d3ac01c473300611dac2ac7650cb5614e25d85ccb06355041745655878e60c22b8c4b3092d15a62b485710e99207e041807d053e5894001c029017d000602685872caa000c000881f0279614602481550ff156fe11195bf0449613e041807d05d161360298033047e050ac25c0ef2a3d61261359603073158de081815b2c6d611e12f984582c21fe2bfcc6db0e2559de0b097f8801300ec44387f90012116a032d67700c9610e18d8128b0831aa435a82b0b07f009423a580981ea6022c1ec0a301421b02c1dc76530155e560779794b073452c0e08faeb06f0c0c019583585120192c19c0fb05d91946274865108e960c617c97a92e920c8ac17c6d1098217cc271547382ca51cac16c4a50aaa1354444c88908b560ae3c2949ca8d31eaca345829aa824ee4c13c189030a500ac12c0ed0195608e25f84e29a2718fc31e87470e761694661c4b3092532e66618cb90c12344a661c60f0c0a330ac10d3650f2a4daa164c6e90591607e20680c71f2d606e0b2981b028a15342f2581d8c7e18ec23b5815b02a076ac0dc16530331684afc85eab02f151430d85e4b02b20944a658138dee19c249ac4830cf624d2be8c4a5088613e4be8567f829e59fac08c16706ba050ac07d435301b23542de580b8dae195a66ec64919b9602627580bead07046cb41580789b660160449804afe30b04bf8580581aa02b2c01c6dd0cad0a6614c86c0890b13e4242580183d608d2bffc03b094a50d2bfec4b501095fee3ca85beaff31e6c2df57f79132019abfac7950b795fce08981a4afe3199c11c42b9804e0332157c2af0d5e0ae2bf7c61f0e29222644485b8af571224bd5845eae975d2c40c57ed89661242bf5c17507315fa61119715044d5f9e2bf81488b7716ecb38d67111a15f9622384b108e55f8e07084d701595f8604580ac890b127c24257df8a7e17aabeec7870f915f6e36b8710afb35af40a257d782ea4edabeac36906de1d32be9c4b509215f462c58484af9f042c0a257cd86be0d5c3a657cb8a7e179abe4c7df1a655f1e026968aaf8b00640108084af87005c00f8084ad37127c27c8518acf7200cb3d40138026002c26e969b01595f0626e80acaf7f248c47e866caf7b01342219544866f04d419483370e995eee4fc89f728f159ce0ab9672812f025c04c86c0af73166cbd757b78ff2001c09257b58f6a17f2b85c2612e155ece1b693d6af6301ec04180bf005611cab54c0372d51121e2218667090d02be04484d7015d5cde36d9736af5f05a4afc57ad807a03c404257ab910a2242bd4c3c707d2247abd3c44b08f151fea3f8d3aaf4b040c2ae9690af47040c18d8122af4305a42cd8144af3f00c40168477010204d2bcec10302b61564bcdc125291a16e22d0c5a1022e0512bccc11327d95e5e12681eb04112256134865680072254a1a800309095e5604e80ccaaa712c4aa957938b0e37e2bc8c09b2805588eb118eacaf131ae4bc4578f80a2014cb30578daee238cc738831d1b855e2e06b8dacaf130adcbbb82b4af0f36ec0ad8e2899df19fc67757858cce2e4a67dc63d2f0a33ec22c8c97192319e464857858d0a19ec647845919f15dbe31d863d176e2eec33f8bb8aedb5db476284a51dad529ebb794a71c855e0e18e9626af03057c0ab8dd2aeff2054092577d808200f415b577b81ba5de604580aaaeef18ec320965eaeeb039c06c8dacad1f18ec31e8d1f2d1e345aba8d75117855dce18e8ba0aee35dc46e383171b795dc618c831b1c6d58ee1c9963b07315dbe12c82531c615db625684a91d7951be0f5946eaecf5d9c3fa576b81ba03946c157698ff21fd4402967b902259eabb3c81102515d961999724aec7024c06648578e0e215abb0d75f1cda093c72c575f84ba094c7224597896a165abaecdcf0b0e36dabadc8f510ee0eb2bacc07b00f20e6ababc2bd1b695d560408083073533ee31d863d1a0231a6679867919f5319e6368c690cf6319aba9cbc317765d4633c8bc8ae9f2ee433d8bc0ae9b0354a1a574b91b216fa9b9c4f926e55c9631d86412e495d269cc88589c07380c6fe831b1b715d1e3248e22ae8b05d41cd5743809a01246f74cdf8c7618f466f867b19b95d0639d87470c7a18fc24985aaae7f15745d0573dae7a1e543cb8e7eae7b3a2c3cc8edcae771a942ee55178d9a1164a8b57399c46156c714573785ce1c52b9ac8ed0fed165e31e863f0b2e125242bc2bd10ad52d63bf83ef0cd608cca5a5733896e11d2b98c2e50e215c6e01f971aae5f390c6eb831b1d151186033888d08c15cb64a3887307515cae76b87091cd95ca60ba808504d609a4159572784860de2b92c269044d5c8e3b0864906415c8621f84411cb537de7668edb0b0e37dab8fc26304855c7622c84831d715c6e086809528055c66472944b07515c5e0c58187006556ae3b395aa8ff71fec2dc57158dbe1952b89c1690b3a051ab88c4b50b995c3e22384769113222446a570d84ca09129eec16327b95c2e0f88222ae130c3413f83baae0f1b74233865cae0b1b8415b570381d6547ab80c70d0e161b02b7fc4c70bd1501e3a5940692671afc13f828112655bf629b85dea6df103c9b756d988b25b62af2c0fb0e1d56c629e95e48e3354342f995b08e2f1c643548716ab37566c1a9545f8db2517a496c63512595bee0b28144adf3) (ReplayFast.packedGroup 6 0x413acbec483205965ee41d8236b2f31bd447a493b8f0224eacbbd39911b60f2c2f893a0b2eb014c02a8676b2e71afc15959718be265b2cb7c4550cb165b6304945cb2d70fd4ace5969a8fa1462cb3c3df2aad65960f88378b2c707c4121596187ba555acafc40f2ae1657636f8658b2b70634b7659598206048acabc0370076158acaac6dd0cb1654e183840f2bd64dbaca8c17f31ed62a63be86350986180424198a91051653e0bf98e110f65812ca6c51130455456a8a864eb2971e9417d93f10f024e6a37fc4590ebe18cc26085ef0d9223dc44f88f527c61bfc271594987d209cc1d5594787c202f4b53941eadaf5b5cb004177871e04bc09f8176922b157c4608914b28b610438959438a8a1d32ca0c6ed122158062f79600b27f04fc2e38176b27b0c2c01954bb878e52ea7acc455023e158a7abcf5909aa3d5ac30d86131c164eeb2681a6b27321d42ee99378d422492c9ad92b31c164ce1e39876b26308b43395927817a4bb4c9358878606621ac97c6fb0f0619cac96c26d11e964ae3d288df11ca2494a2586a3075d64a625c8472b1c317bcc7058c582fe41f2a9dc4832a7624b2976c3e103ce04bcc7d50a9a5da42a4c6259278dc21ad4b4997052efa086c9d25243a4863f940e9910eb10f09e4c4359258d5a1afc15b5923acc606aac90d8b1031d647e020803d055d64760c7810d035d619e29a817f0bde1304c33937a8b1f1dcc2c744778a4211dac8dc02f031d6466b41818eb22f0fac1fa8b14aba31d9cae84f5da5f6135c7ae53b38db24ecac6fc5ef31bd6456c87943aabc31dd4af059138f12526ac88c0c70c124062c87c07f00f20ba2c86c0f3017d642e2da8d26b2135674c7b9907a816212ac82c6cf3135640e36a88f4b20309ac17458ff842a0ada90bcfd721fe074c90b58fd82266042224c449099d4bb6c6285590aba4bb291fcfe12216074c91f5839b07206f40dc9026a15b61b4c7e50a9a152155485658fda40e43f40e98fd4b0db61b489e81c11f5963ee05e81aeaae30f6cab858f9836244cac7bc5350c1263d626185deb1e7182448558f1837a07047d558ef80f601e41cc58afb15e2f341c08c1ab15f0e14c5758eda31a4a742e9929aa80f4a748049811037244b2499c933280e0f02c75cd5931d3351c33d8d50b1cf1a146a950c78aba431ac2bc6350efe08ccc2b58df8ebe1164c6f98e18a6a6382c72c8e131c723dc44f950ab1c313042ee58dfadb6193ac6ec6a931b71acc27658d9889211e2c6bc26b0731635625c8476b1a706bc0799378b1a3409490a81b92291633e10c8032b17711242394b5588320ef2573cb5531762b9ac61d8c3179e0e0460e58cd82de04d2c65c265048563260b4814496ab0b6c1688b549d0b3a14740882aa6074c0c89c858b25e9631e051809509e5631698090af0ab64bbac61c389070a2dc2c60c5350bb962fe33886b308a524e649c86bf0bd162f669c8cd70c023492c5dc2d7150d0ed63a583b50bd54f2e9e593ed0b5d62e61f883f5161162de27784f300861312c5ac6ed3167120ca9d866cb16300ac2a758af87122dbac56c6df053a195ac55c399067d62a64658590b14f240433658a5869e0b1cc51c84f10c962863ef87d51a11627e0b38144b13b54c4068809d0781626e37a82d104de6202acac2fb02fe14dc9cd9594a8b351649e085eab1330b3c38b464d8d961d643265897b1265c5c2f385e90a9a62562668032b127152c26585e4b123010403a803f00e60e6419c588fac760ceac46c03331170154aa65889889e5532c43c21503ed27fe31e89ff280562161809540aa13149405e96a709de542448b53a58a4e4e92c41c12b0351620626186a72b3961fe36d827b056161f6b5b954104495d6e3d2975ab0f70f4c168826f29b161e6af686b530d561de1c083e7259961d611994490cf619aac0ac6f30c26031cc0a87bcadd31514b74586f860e0f02b2fc6e12e0a597c15a5533898217cca9958478c4a1c5aa32c52b28c933be3428ceeab871bd4ae15831860e60c2bdfc6352f7d57063d595c08d771aecc37400189420002444c4a7111116ee0ad85baaf7b1274bde433782da0cdab34c63b2cd154ee304953aab6b1e04ada54eb8f5653aaa77c05529dd4f9e02793e6928b1e944a2570787c25c1abf8c4af308d5aae12997f0ac1f0544b55552d8f02583aa1ec75f28794da6a969368acef12bcb3b584382b2610aa39c05128e55e8e0ac97a2890f12a424340af81b602babc1c24d2f055cc636d9730b0e7055c09256bf84ae5afa222c637088907be31c81ee8ffb18e43fe585b81e6616ac2cc16930b1194625b8650af9f058cbe75627849a589abc4c6ab2f115a960b696a4925b1bb449656e18dae5b82b32c0d52cc958961339624ac87036cb21563f81ce58fab1ac1672c6956a636395a8ab6f184cadb490f8f4a243a490c78712415c3e258970ead3f1e0cb4f55778ece55dac38c4b329c154160f89504a7b712c49ed53c580824f12c37d6830146063ac36c1b9037a4062c35c40f2dc560de1829836b0d31314a2a81850781619e43c87ef0bb952ee3ab94bab0cb05e4aa0579b82b65e6aacbc6092b2d5c1e3b38221122e5c1c13e827900660c140958340b0c75f94338586190f60eb2c2fc78b0ced518e1359462b0bb11d401580beb0b7099c14f82f28447099c11158598b3e)))) (q (q (ReplayFast.packedGroup 6 0x32846a684590c661a6c69d83e7070a29d453887550aa21dd41ce8345082a571469393ef0d5a636464d930b07922bb2ae2c2fb0f4a14cc09d95c499374fbcb7685450d7e132cc6c818733ca4b74985826b0872560490d48818eaa220234dc69b342614d43aa87752dbe326c2f79a5aa6fb0d14208941c9937699c3aa8775340231e248ac8e528964fc2440c633122a116436688808d37699c3aa87d90eea0bec1ce834507fa05fcd0099350d3669bc3f18c748d371f8c64d46978a6a17c4ade87b70d2e1a6c49288df26f969f643994b8b4f71494d3cd69328bd69de3828e5cb4eb1494c878716b4e71f8c6ae5a71904e0762351c8df11ca2494a2586a3075969b625c85ccb4cf1f7c1ce834534da69bcd3399b134d31f8cd3885330eaa34d41f3813b0c2e559cd345a718eaa1dd4d005a6f8c321e14d305a6d8eaa1f641ce8345082a0f9c3f18d5d0a4a684c69d96e9334e667cd338aed0a6604ecca5cdeb3295684e3ec87550eea684c66c5a4d8a4a68a431381e7349969ae3f18d34b4d31dd417d87a51aa20e1431a95c5ab8a0d42adac5ff2b69699e3ef87d91a4e1f8ccd88d20b4cb1494d148627349251e2d31c6172ad5698620887cab3631be4a2f555f8f06559ccd885ff2abd2ee633f867b1771697e0639032b4bb48840dc9030b4b70ff41d754b985f652e2b6fc6192dbd0e9e13983a6b42714d4d095a59888e11d2d27c8732816693ad2bc7652e29695609d8ce2a81f1d942bd857708de503acf2c2b1056a085401999e5012a17aacc0c5770af6172423a56958da26602a92d5252d29694e35984f4b4a31e94379827311e9693e2ef86a5124d6936d2485ccb49712e42bd5a498db2149425c98dbb1b6517aa95d52b0f79691e09d8ad0b48b04ec6885a4388aa15ead20ca8507c22bdad1fc53d0b825632d1ec5a90f124f6aab0c5c10c55220644087952ac168ee37886070f7968e6378860d0f7968de07387f4b4631bccd185a358d5a1acc3885a338c56614c3165a318de22cb2d17c333035d68b608698ccb457149438b5a298a4a18b248ac63308b22452d13c47d0a05687e05b84c909e5131636e84c5343e00cab77c27b2ddd68963c485a8b447058c0a35a21818e184c81a5a1f88ce13b2d0ec0c72b9157d61c195f4b43709ec17458cf8dae1d9cc675a1990d20d42c9cc6f70f1219c2b6ec7552db90ebe17d87a302fe67fcc9c83aeb42f1b6c3885a158bfe54b2a22c3a7288a1edabedc6f72fb5684ecff9950b4031814d0059a782965064cd3573b880e18d4b9d5a1184d64f1ad07c043007a13d2cccc7893331683613498412e61682e119887529020d3aadec93d126e249446d95bcb4135af40a558a7b14e2322d03c775046619ac3cb834eb40b05e49c75a0384e667e2b9dc2332b850ebeb9d83aeb2071e9413884bf320554be3aa952eb4030ff417d87a50a6a05fccff85df27371a94350939b124d67fe1fe82fb02fe64aac4cc14506e55d2617c827104060eb4ba48324a81b1434c4c45618ac250342eb59fd8d9a574c0fc98410e215b7622c96dd27c564de0bf87a52bba64ac43a99370bbd67ee47082cf11521c542869596b3f31bd425f891092370f4448d9526b3ef05fc2f8937b10f2512c3f7894333ed65e62619978b3ef1edc34d98c0b3eb1ad415a59f38dae1952c4ad893312a1792cf8c18b099a17b2cf7c6db0569650631a9940b3db19ecaf155d7a732575acf5c1a9035e02540c759e9831a550297ac48325e907ce0f9874cb27b0c24c9e59e7831a6212cf2c6bf09961334bbe8032b3a71e143a659ad8822674a48dd445123553fe2f385e90e7a53faa08c6350dda5042c67d9ad319d678e425959cb31b21cccc68394b2d7213ccb5461b8a8a186c2f65817b02e1accce459e18d7e17aacefc041007e0d02c96d1ed224a06e47ff58e5b1ca6382af9c2d12be5618e37b9862922718d437782331225542e44f88f70c661b34c96950a9eb31b7c7ac5863b0c619523c7c63310ee21d447b89250f1e192aca7c3eb329d677623d84b70e1d676e1359580a8bb181ca2e59c78f4a21ccce359d98f16526acebc18d2dfd675639b85ae8a8f16a42d385470925674e3c2861b0f955a2603e9688b3a30f74c3c59cf87ca5272ce6c2713375672e0bf8273337d672630d9414b38f663449156cf87d65b3ace2c3eb074d670ec83959cb38340cc8ab81b9244566fec7b860933766424cdec8e5086a209c9d159bb898605fc1f5860920f966e61f0830104f660a448b821530d166de0bf98e095b32b6433d8adeb36b09ecc3556d38eea5b4acd9c2ff025e0e3c19e59b18df619c2cd7c4b908f5619e13883c907d6619ac9ac535326966b602180410cb9633ec678656b3571e142d240cb81d6032aa1ec535287966a61c48b5eb34f15349c7458f8a66163acd2c6f53301668e29286d9098e13cacd0c18d07ba06aaccfc4c72ac9667631a86ed098623d2ccdc1410a920472cccc22d29355a8e36b871327234e4432b4c958cf632527acc2212d463d64ae854eb8f1a53aaccbd56528aa665620c95f0b327059ca1d4c838bea17c4641599189e611de23b84f4b31f1adc3a6493b85f61d6c49d598d8d461cac1d3493b8a6624eacc5c601298d6626324845cb18317c4c60553f860254facc3d22307664852cc2c4593045660e05e82eab30312fc47a597f838a) (ReplayFast.packedGroup 6 0x54a46995769968e1b2c189874f0a6a17c43f08a4f14a6325c22c999711c2237c3f788f7113e22f44a0960927c660bcb0085630abe1edc257825901c2056c1469768b32f65c46684d45ab3a335a694cd5f0fc2356a67cc45927c61c0cc174b4799f21d9cccb8731168e34a43ea87e11a9661d46a24b478ece665c67c8b47198f1f546a54b478ece665c6638cf90ed21d9cccb8cf30be21cc426187e11a8a1be4a4e942f07ca17fca6388e10fde213c45489412dbe345c5a3999719f21d9c3a787310dea031c285847d090634fc33b822d05960b3421b95dab32f1f7c67c59278dc2649acb7d9c332e164ce47088a92b91649ec9399b8b23309cc1e599f6b0ef02f4d3d58758df25b52a94c7370e62185ca9496d4b007543cacb57e58fae351a67cc7671a921da467a873119f2353466497e5181a2d24ce88c4b300609cc20085ff0c32185c68c8d2b0a66130c0bf9951321266f483e57e58ece1da467a8d4919f235343988cc9147628e43a7869b0eea312ccb08b491a56031c37a8407098618241c298030c3234642da952d0276232446688c3115221a4497850b06a65f943ce5803a85e1f8c6a357e5845a11f433386751a8133e63b387d91a9133c61398b5699df33c4680867b19f131a66778c68ae6b19fc33c8d48ada70a1427355e1ae6a1a4aad2c90b2db65822a38c525333d51be25a8494a6e704ec0638fbaa5eb0e141a852d18db651c2967d83d32313a1607b82f29d03581cb3f4e798136063a627c1310ae93136472813b34e12d5662787df18992206167871490bf0bdc3b1892290b322a4285472f849a51ba236c4b90086013c0769462876b072489d432381e60bca0fed3e308b25b5a090c13b226502a63ef80a9078a1d542a8834507260e14103877518b629c453a8bd107be0bdc576812134e607f469d83b5031a3284b768cd91a4e0c8c2a5846d1a9a11e43198459040639e442f446d8b6a15442364323adda349c1c28775064623341f8813b343111b636b87370e7a152c32a986308e65f946ab84b925e90c8eb768d27342a179a0fecc5b07be2bb41e28121070a07f42d88795064632842f793068647149431781a134f107f63d1875503fa328429283230c6618d46a696e11aad0c8e29282f70eea1cbc491885f10d223f41018d4d2dc2355c5ad83ef340d07f63d182f70eaa0e143ba85ef11023a147408d4d1176217c36b855f03f265ba090c5350a6634eccad8d2681531f7c5e882f714ea29c41038c5b34e61f8c1a283930eea555c69d94d70a6a11b465085ef1102353436b80a9332a336436b8a7114ea555c69d8ca10a6a535c5e882f70eaa154439c873f30c6355cad288df31e502a6538820718b629d4aab8d3b194217bc260853529ae0bdc53787550aa20e143ba834515da0f4c36a8e6f10be5784b6981f903fa227446f885931c2242c191817902422d5439c865d08aa5f94b0084e325a202a49b9446d94e2081c62d8a752aae34ec29a94d705ee1d542a883850eea0d14c3a8aed07a639bc42f92d72da607e410188591a9a0c8c2ae92cf08ce11b4c01945f0e721ad420c83bab0eb1494ccb43b5aaae131c0c683b526ea5ad620c83c2a72305e4a9f4e7387ba04cc3b4957a90c714dc300945a8bf3180438c434f8dae4e44bed423182f2069a103c7d9073a0d143ef820704620e4c5e883e3078e1054c3b4231840e0e141f387df0fb20bec34d87751a162bb4d1f93f11a4e218c43a4207870a0f9c3ef87d905f61a6c3d2839d0eea0d1414196b50726104c7398bd116b60f1c3ab891f2caa09cc972887710ea216ca40832106a20d3cb3f8231045e205440c883310fa081c2fc85fd0d9a65e466c56b5870a0f9c3ef87d905f61a6c3ba8345062669cc6858a7114ea68345ad98751aae1bdc099876907c264ccd0b98ef33da635cac0808107c204cc3b485cb25da06bc2bb8575016a5ad4177593386720cf4a82873f2935599e1f081332aee64ccae884692ccd684e08096a8b41b2f44ad58d4cb417130447a59ed85ca6832cf2c6cf33d9574e3af95d2b31312a4cc453b38f524ecaa92c7652a4966663bc9a38ac131d7cb0453e38ebe4f8aaf1c6cf2bc5119639c8464b26b19ec3388d56b2671b7c1f081332aee088415b95d108d202d4c1b58cf8db21c42c36c1572d51571659e8b4f09062cb2adac2fb341652e2a97c7e319315056b6a873d0bc94df630c9414a61717d449d478f8be217d463e469b8fbe1a6c3c7930b2dbe54bc30b839d26f954be6888385348a0ff429987550eea0becae283510c6a219c69888cb2b6a559a985c69b34d60d141ce878f335a69a464dc7e31a41225630a862c8f1f1f6434d8d3b0eaa1dd41ce8345070a0f9c44a878f0726105473995c51a4e4fbcb768615032a18ac31691ff2f32537cc36478f8fb269cc3c7869b1a760f9c1c28a750eea0becad58aed27e221d4a4083510276349c9f796ed099a132c0c398ce912b1f641ce8345082a4c2c3ec8345073a1054d39878f0dae0f9c1c287550eea0bec3d287672b562bb49f883c910ea3a3c9669311124a571444a85531a4e0e642e3930e8f1f1f646a6878f19360f14a5c8b5a99371f641ce834519361054985cbd1072664ca3c7c7d934ce3284366845907ce0e14d3987550eea0bec3d2887710ea1e3c47b94810a6654bc1a78d273332355a64dc7d934ce)) (q (ReplayFast.packedGroup 6 0x25143b4874f0faa62845ac8273115e05e4ca4944b12861edc2fa8c9f19ae54c4d3d8417018e066c80e48af85222d1c19a86cb0f3e18cc3a78737271e327c2fa87b7126e67e466b448184e665e2148c9450df20cd43a787312dbe5b54a1785ff115e0a44a848cbe852322bc3a78769168e251419a8731285e17fc240949d07ca5b7c365879f0c660a4462685f116613136626893711b6531c4318ce09ffb17c42f98c6c989b1b2c21c87b6986b5064b1a81492f9e01fcc3e833885231d3c3b48b47128a0cd439886f92daa22bca4e83e52dbe1ce46878ad507ae0a44622892107ba62745a18c05018e0b4409d8ffd1f5e643c0a448af8e9e1da45a38945066a1cc437c96d5285e17fc240949d07ca5b7c3b38739189a288c65f83e1115e3114490989d310a506461a4c4dadbe313465a987718be10e438c4c4dadbe1b2c21c8cf130ee3132678d4c70be24f92626cce10e3231b2240c9450e6250bc2ff949d07ca1be4b6a96df066a2d1c3b387690e721cd4240892107ba6274c488c4d19e2343c65f8b43180a2b54063813b07ae3ebcb0e8fd699e30f745a383350d961e7c4a286330ed21d3c39c9509098633c40bc83c104da542c598cb3131362b1aa85c79f298e17c447087ef32f2250454183d72a4d542665a8abf07ae1c64a2f8c5e989b1b6cc4293b902f2506425e8c3519e232a465a8bef189a6302678ccf111ca209c0ed81d9018e2cec09d8b0699e3531c2ef853719c130d636d83dd1a1e33a45128cbf16863014c9380c7027631fccee84591f6512063988945293a0f9437c96d5066a2d1c3b4874f090232fc622829115aa0f84457429199d21b2c3cf863307a20a4463f85f5097e1edc49f938b16850a461e882710df21b2c36c85250e2a69ec16780a705222104424959d168522be67488af11d624f461a987718fd30d636585f507961eda457c6db0d961e7c3199509168631fc37a8273097e67f41ca82cf33c512064a28731285e17fca4e83e52dbe2d1c19a86cb0f3e18cc3b4874f090214dc4578c3518622c4ca6385f10986626c37a88e1154223dc36d83e12a16542461248af915e32a4c8c8b2a915f05fc26185df11ca209c9d18b310be20f2c38f4481996a30f459d817f09024e8a2dbd92b0bbd1206410940b10461e7ca63997904e630d219ac9450e620cd46af9875090116ce43d9950890334dc2408c5702fe2d5c13987691a0e14d467899bf19a9120669b8945066a357cb6f8b5719e2251419a8d5f0df21da46838a6514c2298c53386fd168e1d3c3988d230c0a52742078c1b027650bc66a80c7021216c42db85b30902077441188211152502cacb95c931e6143423e8483193a354c31786d9337219dc2cc81e911c5120637a80c70f4629945308633062607840f283dd05fa3274366890b1a5e5694c4d88e10a1a07e4397884f2b1e0b2a17ec5250c5d0426063813b0f02181429a87a30c6650f4acc88c9118a2334454940b1246209cacb95c931ee042417e81dd01ca127c240817d0fca22bc28f540d8f026802678c945066a357c39899ce866b2d5c206833530062ba219acb5719aa031c4a2874f168e1bf45308a650ed2341c67895fd1a6e182caad8c9d0db2503462b86f30e721cc413d988507b605e4c7b990911c223943f782cf109e209c4a682b1059a077cadb8335045a04dc1bc8c1ab0073354afe8d3716ae1e845a38633320957f6a068c5714c6299ccb0540d96ae33c439b940d3006348c3bc86112c32252c4a3884f10e6629c69b9a0507563354afe9814b14f2d5cc018d230c221de4b0c894728161da4683817f314d600e5ab87691a0e600c69b860b02fe665cb0c87252bba21e43f798a6b32f1da468389472816629ec7b8cd4b0075ba4a06cc9d168e33c45ab894519aa1b3437987a10c66031c25f861310520e54a27884b0a0e5034ace56d78a6a11642f78562ab1f0b3c1688ae90db66512aadc4c10bde14d436684590f4218ccad2890b287a238446f88f7113e23d445e93e309ce138c375856304b212b4070815b2bc133c66788ae904de2d5a678ccf116ad523e22c96d72c1133c61398c57310a05e41ed89450db61da46838cf11a6e14d4352869f0f42298c5338b470c16177c4709927193a17bca854cf199e2315c1ee8cf118ae1ce4136955a90db20cc4364d29b14e16424a2c9450faa25143ed8d58928b600c4a287e119a125165a398030d961e7c69486330ed21d3c4a299971a023144cde8d330be265c4261860911c223943f7882712821edc5a883c5018e4e2cac78ae307ca62140bc843903b525165a398030d961e7c4a28d290c661da439b99971a02698c6998b5132e2130c37a948eb32f1f84c01553b8efa54eac01d9bd1a6e2d1c6ac86c514c6299c4a286330f462d5ca7886e907ea3354c4d988115d209cc62b83db324d25164a28b57128a356469487691a0e327466a85111a5e54a469b4d2fb00663ca4a2cd290ed234bc63689452a5233a2c11c0fb0a5d25163b48d010be6130465486e70a222cc43048b470d961e7c31987690e9e1ce4acb88a5281621cc3f683950bb625143db826d02f230d41e283c0aed31814a864d2faed234a469785f52a5231fa697cd29332e5da45a386cb337a32fc63f86e70a2212fc22c9823113a226c47588a327c619e469795672a9a17fcd1359bdaa5234a2ccbd7691a52) (q (ReplayFast.packedGroup 6 0x50bc37c8b450bfe031c37a82730f3a230cc678c810d9a12fcb6e95c3072a23c442595d327c6511c12c8944918716d4299879d1a622d1437a80c70ee60b3cb14884d118e557a3b3d5fd09ca042439887690c3614cc14885b5168e1d9c37c942f0bfe542c461879d28be277c64948c3968e0a443b484e50e62186c08495fd0ece50bc2ff950b0df2517c63047678ece1f8c66947678c0a14cc2da879d0ece0e723cec6ed12691d9e26186fb28a657b41f287e318a62d4c0bf8273272210e483e439d8fc63542084c2910fbe0a443b4861b0b6a2d1c3a787e30ece0e74c5c879d2946295c6698a5b16a60424626479d89ca1cc4c5c876905222d1c31986f930ea50bc2ff89310f46542c3ce8bf1161226c44d98be50db266e4c828a9a8f3b0a441c284e50e6250bc2ff86f90522186c3b987690b6a2d1c3a7813b2b3223344618869125e0d4c3ce822d0cf6517c3398c92926362e43b4861b0a660a443b985b50afe2d1c3988cc1168a301cd22952d0dea0e14466893510d234c4c9883528ecf0a443f184e50e621da4a97841129391b16304941a8c370a4430d95fd1936186cafe964b09ca2d1c3198731293a0f94c3a8cb71a221e8c362990515a11b1614887690c3657f439884e5168e50bc2ff98751a22542cc3b8c788c370a443ef84e52c961b143b482910ece1cc43f196df0c325b2460b952f19a6559c35983ef1aa263a4063861b126269aca7984370c120f6c999564b89ca0a44b2587df0fc65b7c5a9564b8fbe2cf2587c69b161d410e8218bfeaa5f305c34d8c52a0871a6c61f46c585221f7c362494583d620b4b13472f80961cba362c29109ca1f8c3628cb72dbe334a362c4e50d8a103c1f282910ed21cc44a28c9b2c9661d4688494585221f8c3b484e50ece1cc430c96df2d92559c5a98c530d6663a406382730c3634d429a99bb0c1210e49c8461b89ca5b7c3b48291168e1cdcd3189450c3654bca9884592085592e29a8c3f33962cf29d1c7a527451b16afe84e50e621f2c30b86190bfe52745a38633167a34446908cb70f461b149c58c3f32be2b44ad1c3f53135556e37c9430aa1319ec4964769abfa1da2a63c53702fe177a4a1c9430bbd4e8e304938b82fe130c240887711c230d69d195dc8ed31da45998c35186e100413984e50e624e2cc3a96df285e33ac67185ff02fe592c65599bb09864e442ef843533854e8e39685dea72305fc26193a31042502c43985df0e5a4ef261ad5fd07ba139414887670ed21ce43988b3327161be4b6f87c912422fd461a8cab313a0e14d2a80c71f5e3eb421b84391f56676c7d2538b85221da43f18d029287239441381de89cb1da44a184e53142342a272c2910fbe1392325c0c732da1824c9944e5928633644a18b5b168e0a442728d3b0c12542c65084c329ae568c6ae864b27222384aad8633271513964a195a31aba0a445a3873709ca5ba4ab585ff16b61bd4a6386f728bd13964a184e5168e18cc65086cd27c623c4a848c5b16b65b763d29a02ab47250c14886fd34e525163b387692e1e66bc4a2464b928633644a18b470c961b3caadd87715d9192e36c85250d6a250c38a82cf29ae1afc1368b470c66192c470995131ee316c0bc95a316b60f9437a98808c97149436c84e5168e1d3c47b955b0c954e4669d995131ee4e4462d54c799b2355ca638d26aa871afc27644e5abfa1392a67c7732a851c9e62d869b183d13964a18cd90e4e13944f1c60f1a4d1396393894319b21394451c6091a7513964a18291168e1a146ae867b1aae1bdc272870f0d5a4fba393c731168e0a444a187691a1619ec6ab89e30d0a357437b87672e1e517c65087370c66526c36684e52da62bb439388a3278a533a451c5ff1146349c30a950b1a75228e2da87732ab91c9e4518cd889cb2d1c4a182910d0a35742928ca10d9a336428687690e6219ec6ab949b1a1618cc39b84e51146661444e889b11d622f43938b5b04de67e2393c7272db9228e11685ef1a762cc462d87a504e22d6c282c4012b8513964a18291168e1a146ae85251942336425f87691a161164366850d0e6219ec6ab949b0dee29c453a8aed0db61c4413194650a0a139405383e103ce04bc0d7450592862d6c37a84bf0e620a445a389e308fa226c45180c70a095b4e36d870e93c719ec3428d5d1aae1bdcc9a49df93be250c14887df1941277eafe89df0ed21cc46378c270df65b2463c96d528a614cc6408b1d07ca672c63049df8e6e2cc44a195fd19421bec3b48c6f13be278c1488b470e9e1cc46409453163a0f9420796c917ca31e42da8c610fc60422b64c6190f8d57f63ef8290ab1f182c3088cdaaab71154276550b921650f4470879511ee4f8a9c5c6cf2715542639b8b30a98f16d42998934989b314c52c8a5d32c234d2586c6f10de62c32598c18d33c254fa4a2c7370e625b224a1c7d905211f5e3eb8d02915f182467843ff960e0ffc58943358d4a5b4a148c3350faa22bc1488a6b14da31644a199611a71250e457829118b229b453587691a122d1c19a86cb128a1d3c2f889430f6e0f141eb8aeb0db609ecc42992702f2327c26098e492870a4419a87691a1224dc46d997119ad22be1488b47066a1b2c3b4874f079622bc4a18d091a7217c43db9977126d250e3ea8334915f0a4445783e907da2d62457c33507960e741488b470d96) (ReplayFast.packedGroup 6 0x29acbc786b10d6e1ae43a4863b0d560f749c99829304e5c741e183e516b261ec137884110923512ab0cc970cf65e3c3a4873503f25584b64863d14d61ac435b87490c761aac9c9820330522baaab0c64903f262ac64b98e90cf618f4c548a6b2f1e356c35b87490c761aac31f873518b20f2cab0947b07c60cfc0d18133287e62cccc88c8308f23b02a3dc73b0e920b94a09947aaac307e431e8a6b0d721d2431d86ab0e6a0cec738939304065dc4575810b2ac20adac74cd5b31cb1ac4355871094d7292c33d8a6a992b325464f4c979ab61ac43558c970e215c76575867b15c1325e13598ab1ab61cec35887470c761aac31e863f0e1e6414c749425192e3554a32852b28be124c66b838f02ea059c23a8c9f31ca16acc50971d1a49641631d98f58c7a50946a558e9949a19ec53658e58e8e1cd4a1d817502da15dac59ccff0cf63422c55c63b0c7a35346ab867b1abd62a631e86412e3e5982ba3d7471c29629e0ce81910149628e35c86ab05660b94a09589b9a9a080c576541b8d6e1aaca0d543f8c8218fca1f588d85f20f3c190587d9b82156c73158738fc23282a1fd717287d605625c981cb007066409681a301495ff631d8641053a5e461338224aeaf14dcc5456c987ba0ceab1dc6b70e8e18ec355863f0e6a12dc25c84f30aee11e2ad9d3a52ac956b60059872aac302d4a0154b782265e42a33ce751cc210ec7105447aeae396292fc3190636497aa19c78d081e57f2699c63b1a655096a1287df1aad509633d93cb8fbe35329c9cbcf177e19ec5e353718fc234129adc6af0d6a1c426adcd5934e6357a6acc7e10d3d353e64b8a708faf1f5c6834d338a7a1d94b104d1f81ee6402680c4bb28cd3346018823f0925325e3ef8a6a98a31f643ea8a62982b0b4416d898097930cc41c84b51b27a4e4a571d35f209e13ec9ad4975818e25d252ac06b00de1732529c265048129461379446949f014402a85ae93df27bc4f6803290cf1cfc9e547f384ce3a1234fc7df03c919de20698148c97042cad644e580aa5ff21a8c6bf0d5e683a16ac35531460b32165d3192176156c995422faf521fccc3d41e59ab21f545a894251a3e356cab08c51045e305409d95b326e234cc30281e505aa294416542d59ab655846289425045e30540f28d0126e234cc11682331a9e1e0c37d867719a211f432585f11ab10b2e1fa822f182a0b2c16282cf05a22b8c16a88df11ca520441383530876077216acd0126e234cc4859421192d0b2e4268851290220941a9843f03b908be207963a83cb15441fa93711a66347c302853714a6293cad9813b09ca2f2417b838106a22194433884f104a232ca198591094229440ee81e303ca16fc46a9435045e0b54162c2cb0d3e0b12528c0c719a1139652a8a5102120c04a5b8d4f0f061bec9d785430a8255bca9f83dd026606241a0988d042a1392a5bd5b31a3e4dc469982330dde62cc668542599a252dcab08c511ab62d441fa86190f0a4dc469980c70dea509468087cb2ace103c6a78c15046635643ad997111c2213c16682cb0d3a10dc457542596a2031c9b88d330c12130c1fa86190f0a14f42e09425335604dc23e89432b9205e44569953104e3054d1f81dd17920e4c0f083813222544431454b7a6e234cc66886090a62356c30c93711a6614d468085c1335611f43c29425026e1cb4391956118a22d441fa80c72b92229c4529481281652dc2078c1506a268fc1c08bc8aac3356c9b88d3307d62d4466886092722078421a85350a6e340468f86192ac110d61f586092722130c139817f3376177c21a996b11c10b1e37782c6a6e335649b887d51ab54dc6b648cd10d66185cb6a98172ace1cf43c38d1f1a9e4dc42f38c1509065064307970f82764592b64c61731264fbc2f48d1f2ace33446a7849909062d446689531208f183c823564b8a6e66eab1dc7b90f0e52dc47088a92c76347c66887cb0f92514c5a885ff0c2e1b946a78d330906031c261850aac771e1cafec6190f95578e30b9896aa1f130c431950f0a1552de6ad94b718a2578c3e5861702fe34caaf1d5e31ab552de6ad94b702f2578eaf187caa96f296c5a895fd2d3e1f3cca98d4f0d6a3054124823307860fbc1808bc9072652daafecb5119a218641fa80c727022b8c17582d11ffe24649f355e38bfe186430b8d1f1a66334429b98f4aba712cc24a55b585f21d74a2255638ef218443de48c38efa230a2f6c7a9331e17b2aafc7770f7954b63bf95b4a97314d4ab145db8c12176a9bdc2732b3a52a49bd541b816e13d29fdc93f11ee578a98bd4530485482e3668759189b17cc3db4b478c661b3425f8828858f0feca5c823329520b1a52dc30d04fe0f0a52bd01d241606e48a049df86760994b1d494582120d0419e82692b0124d680681b92261244e13782d1122524c6234857a91871bb49fd4769812a00ca3b3c7a93285101620286130f79186e0848075008200fc03998aa89cb0864148d3c50ce504263b381092bfa3304afe81090522139439887e330ea334a084d5fd02110e7685c855d262d042608482910ed2186c2da853309ca0e745a3410991861394398810930ea2484623492fa8a652746a848c385221da430d85b50a6613945a3873106260e74a4e83e511850e761ce860f0f390e76d3586172ace0e72461c69b0f4a16d4299863330ea))))) (q (q (q (ReplayFast.packedGroup 6 0x366a6a1c03f314d2df624d81e50e8e18ec39a8573096e5cac585973516fa397a64bc03f192d2f1e3ea97e51a912c2e33d867903c92b8638281e4949706e46c9498d931a0a160d881b31b2105b60b68285154a0fd40b6c16d050a307c142816d0fbe30724f2c6b70d5613b20b6c16d13c9091631e864104c609124c6cddd038a3652209c03f0c8218fc04d810d006505b631e82850c8209244c684131c9a05b473a83851615263635c87491aaa26341e097fd149608cc31e863b1a861d2435c83c102da0f74aa08bc715c20e041018e3294971d2435c898d078218f43208285049205b472383dd3185263631e8641050a09244c684191c992636142863d131a08cc52598269aab05b41428d55284e1064a338e612e060af46d25427850a1ae43a496b49aab18f432082850492391431e8641050a09240b6843d1c8d1c9e3938d0a9617355460e823316b126d658583fd162d05b614286b10c7618fc0b68d5b28be26d404084749cbf3ab47528e371cbe35e474e84db05121c1cafd4bc997923b1a515ca2b1c49509625184a11db92f2676b86671ca528ae70b86671c5d18c625484af1d7d05b65158285284a18c40b68bc8a84b356c35886ab28e9325ec0193dc985318f4320970c949b18f431f84928c6318f414286410d56356c358871104d6091451597fd2d3218c431d863f18522934a128d4b1aaa509c64b96c98cce59062498eb8ac473ae43248e3a98531aac6ad86b10e220a143188c2902ea635a614c7470e6a15e461454278c9238fc2ad8dbc99ef35fc6c2855b1acd28ae52686311ab60a1435887470c761aac31e87350e22517c1358a2b31ae56040b68579185250946a584591c4610e4a134c298c7618f4c598cf6949b356c1428175136b1ac435598d70e2118c631e82850c821aac6ad86b10e2209ac1228e590e1e5a6407d8ec50e8e1cd44c693c71bae18c42bc8edd0ab630a459a46318d561ac4388826b02ea18c24c6c9b5149a08cc4c655e584d660caad0d7391b7553b6ba38e2ea84f3a8474a855b1b8d4dc69b88d0a9d6f61f47344c958d721d24b644c2999fe08cc5fb4be78882388a552c3f116152a5e5f38c71193e1a6c6144a2b8c7618f464a8c8c934718ec3209790909335fc26d8ebc8c631ac435594ed0e1d0a164d18a750c620a144248d5b0d6218ec35586410e221c3c135962529da0e3c0b68bd112de588a4e5c3c718b5268e31882851092356c4e589a294170f541e58b8493971ac4355947502da1ae43a4964107363ab41e58a0b1396065c1e04a0b807a1ae43a4971b07822a9405a812b2805268e31882851ab61ac435589a312de1c424d1c631007a21246ad86b10e9218ec35586410e6a3ab41ea83cb07ae268c1a096250e21268e35886b70e921aac5c289a330522a5a4b7c0f305466402318c28512de18c4505832f10923ab421084171d6d282e142896f0c620e344248a2b14165904a13557d8fbe327a552c3cb07ae2a92a13cd8b1c863ab41468aed07962a92505c28512de18c41c7838d1ab6282c39d86b10e8e18ec355863f0e6a1c3ca76945f0c4a187ccc08a4f3465282e4b7863114161d1cac6963b3039282e3a3896f0c625684142838f071a21246ad94271bae3b74762855b141653b66a79464a84f509c6ad4a2b92de18c435c86ab07c20ada318c2851092356c39d86b90e921aacb9286310566628ca1d8167082e0df2318c3e30c622a24756496f850a21246ad8a2b12dd509e35886ab0e1d28ae35c86ab2eb2362c515942705ce55f2a13c6b92e3a54fa515c07b0d6218ec35586410506089472182892bca39b24b7c285109225bc14199011cda0b444f2cb5b12e71f7c5ac496f850a1ae43558973008201cc4b782b705660f6ca1d497392e60a1442486b90e9228acb8e83c306ba2792515ca2b310a609c536ca750fbe29b2515c3df2f1127966fc81b11c2525ce4b982851ab627941418d1f31c927964248e2e92e70a1442486b90e9227941ef897312de5c741e1835d1c5e1cec3a387490e821cd40cf961b29d927963a486b9078221246ad86b70d560634b8e977d304e3b84a138a75145617cc4f2571d92e625bcc1355619bb6364c0dc8dfa9ce310e47384d6384c6504a142c2851092358a744ce89087e38b26b1ce2f087e3a2a5dac07500e20ba2142c63d0c8263a4b8f82848c6318ec5768bd118b60f24c4d8e36850b63a407b95612f1e21246ad873b0d621adc35c87490d560dd41428631082e0ba4bbe982895f32bb41e48c5a8c6303dc0ca9831082d0a161f282cf0d6e1d1c35c87490c6218f403a82e5082e358c7219827078217aca9f81a1033e362cb978a97178e2f445da8af90da60a14377988117355b26c1383c0aac30104bc7873b0d621adc3a4863b0d561904c748267044a504c1ba9829082d176e26185da9ce310fc7384e7b9c8e199c73d547b81ea02129c9c4eb08e938c631e863f0b3a12526a2c6672bc1325e71886491c9d212631d98f50c7618f442494251aa929ae2b698149093325cc7498a90c7a29acbc78d5b0d621d24355873510925ddcbfe8267067a058ca32870e9093558431e98ab192e1d2431d873510920cec71b83d527252126ab098ab192e63a431e8a6b2f1e356c35b87490c761aac31f8735109251ec1f1833f0266068cc5999911c8250fc6414849992e63a433d863d059e) (ReplayFast.packedGroup 6 0xad47048103027a39dc0ac8287024620544038e630c6235fc144847e8c63398c09e8e77034218c2435c43d1ced207615a8e09020604f473b8159050e048c40a8807023e18ec32096b50452398c141847f1afe0aa4318c42f1d2911fe04580df01550a1e15a8e09027a39dc23f8159023e00dc31d863d0c8218fc18d83191c723a54b5a822704520aa473180831d8a0a0c6bf80df2ef20a1c40242b5827a39dc3188e23056a0c640ca8e94856b04f408f86b70e8e1d2435586410c7e1cd440e8d7f056a38e419f886b1d2a5e24146895712aa5c5c760857b09ea2a4454785ef15150ad63188e23103a04f408f86b90c761aac32096b510da08a40ca82b490db04f43a4811f0e6a0cf4435c63110d9207631881931c4518c609e843f1ced11fe12f8ec4850f5f1cb20413d827a388c31884411cc504f63188e63050e11fc09e880301f206540c98e951afe0a2c06f80ab010e02240668da88f771cec35886230f763b0a318c287027a204431d86410c6235fc01e80952c4a066c71c8e95063a064c7118157024603fc080940300a237b2318c81d027a200c3188da9011202ac141886b08fd18c640e8631050e04f4408804f29de026c5f38e2302ae59ec091828301fe2ed4a014be78e921cd40b893ad2875207623f80fb050e035440e4631850e0c4cb928e39063a3a5431880dd10db0654711463188fe03ec143813d100618c40558089103b547c6d4463186265c9471c847f1d8a096443680370506080caf286fd103a05340ba8ebf0c621e54b19481d862650ea143c28717ce388c09e8e09020611fc408942702450a1e09e88031c120a1c6bf881d1cea398aa13c15b0c4a3afa40ec0df103a5de273acbe71c460c4c730c17128752f9e70482871afe11fc09e88032ef60a0c40e8e6310d709acb7242879c120a1c435486d809621b46148e4e850f2f9c7318287284e040c09e881102460c4c18e97251c710a1e0b8847f01ea00f409e882f02b6053c75f8ded09764edca398e4f04d238e40d08e95050e5e0a5f3c47f007a040c09e881104d62f9c091815b029e3afc6f684bb28e52f9e320863b2c4a38e418e942690d7388c7049663036636a2276c1b71d8511fe2768e6317ce13b4731813d105e0e7c7279475100621ac6bf81a108fd21ae053881d2c7a02ca40ec63b0c820a0c14496591c7113b609e882f073e393ca3a8803103a36a42768d7f011221ac71180ab0506268c73a8e3890d720746d481bf1d5e21ac0d98ded31fa3822276c26b01e613b415182e889db190431d96251c720e7c727813d105e204474a831d2f060a0c27680951c12040c09181571a3e388a276c6b70d5613b4c86481d827a20bc1cf8e4f28ea204402794ef1c72207471181572bf600f4049940301fe398474a831d0245398635b86ab05463982afdc39f1c9e04f4417947529de207471188031afe57ec14195d92c7b212476055fb81da6402a77c04f04d604f4401863b0c820104b9282252c4a0c4c1418d7f2cf65de40a78e09296e37b240ec13d105e0e7c7278e39103a35fc73ace751d2a0a34bc14e759afe04f4417839f1c9e51d440181951c123b0442497e0903b068473a881d1d2951d675e863b0c82039c06d80e101ca398c6d48d7f1c460684b128e751d2a38e440ec2832f0504f609e839f84ca504a09ece4f027a37b40a794ef009600dc1cf80d30fea5db407780f92e710e7e727813d1bda053ca77804b006e0e7c73194751d8607240de8e091c46065423fc4371d290e7e09e886b1bd904f609e839f1cc504f609e80d301be0364a33413d9c9e093c40e8eaf027a393c025803708fe1ae40ad8ebf2f321044a9f8392903b0e7c2158e628f9f5f9c244439f84d6059c1cc813d9c9e1cec358813d06ba3abc3e7839f02ae056c71186211d7d0e7e1ae8eaf068a20e401b863b0c822074a778ec52e3638ccb1e81eb1c720104b928269044a0cbcab88e95073e36a406c80d52bf50e7e028863d0c7e52dc704839f16aa199c75c85a3093158f6b6080cf1b5157ee6bf96251cc5207640e94ef84a63b1240ec0d3009611fe3fa971b1d8904f61a28e4f009620e440e80370e761d243a0863d0e6a37b40a78101027a15fc4358e63049e57ec761947500fa034cb9794ef0fea36a475c82bd08fe58f2a3ad6c928ea5ce66d481b91c455cbe39d87490e8218f439a807d01a603bca77972f0fe95b26a3a8e230362547c70455fb8afe18f431f85850b163afca378eb8a8eb18843118ebf1d7a12acd1b486b90d6047c35b87470c761aac31f87350372074c0e28e231d8638240ca81930c42188c74a84f11d82660475f855910921ed46374e338096094c3fa486d8096012472783611bd921ae9ce8da887170e2c1a2834b068e57ec6f68eaf003200840b284110292106464a83df2dbe0baa1c5ce3301ee094431e863f2e7238e40f58ec528ea0e2c436886b050620dc174823701065b22436c38b10da0812b9cd7fd08663a52b97cebd093e3ae2b8ec09301a60332b8dc49b0c62128cb86ce311d715ad63a487352ffa0cf4bbb54f7820253daa3ac3132eee38e418d94749b4b06440858da4abf70d141a595791bd951d618b8dcd033e3a52a33cda92ec635faa13c1a11d2939d635b86ab1cc313b4b264e338f2e3b123ddc3e50f75369602880a48f9f3b0c3ddc7cf0f7605b26aac0d701c6)) (q (ReplayFast.packedGroup 6 0x350a406cd7f0c7618fc25b847509a26014400880d2cca2014409880301aa00d4c0e8551008e030431e8641057e0af46e5944704860994130824b1d16390c61598431dba29ac6eb4dcb896e60743a38735094609743fa8dfd151e010c31e86411c0e378402880a5021636fc6e5836d0491378625b981d151e010c7048a6b025a02940298e5502aa3782703c14d1c0e0644704c63d0c8236fc6db824304ca054c6e14e078226050c0c88dbf06da372a6fec11f1bef18942bb4ded829e684a6bfca8f1afe35ac0e68dcd8c4636226bfc4b7303a1d1c39a8625032215da615c4a13089032631d863f1c4e12dc547981d08ea35b4268803501120354056880510022034064881310fe15440238e2f094617ec7148a6b1b7659fc6ee8c2b1c36056412f87f8985730ac614c361185130ae71784a308fa28ac70b848b058215fcb1a8e208bf7128c41d80470e8e1cd42d897f10aee386cbb28e1504b261446ee810b0c9660441a283611c425aac70b417b82f638ac0bd85fb0021308676c85871be917ee060850d0bf62a72546c0c1153917ee35b86b90e9218ec3208735032606840ce83c11d4a37545c795652cb618ec3208229151a39020bdc6b70182143424f80db008e004435c87490c761aac320817b0bf62a740c981a1033a0f047038db9171e687cab28c21303a59741148dfd151b0c745ba8b9907a22a32610c0430c76190431f806f010612e401982251c26383c07f8dfd02b6156412c96a8971f1d1c31d863f0e6a11e423a84b90aed2a7635b863b0d5618fc279847908ea01bcb1d88e7825a350a2fdcdfb0bf6036c6b6808909b665a405645fb8a1a036c02380430c7618fc0cb86311b7637740a781010bf627e431784b9302a11d42a885cb01765aa412580848bf7066c3da8e1e82f703040bd87470c7e18ec26884790e6a11d425c857700de010c2fd9803025a350c70f45fb8e8e1adc0bc85eb0d721d241e283c10bf630cc0bf8cc08bf717cc6158133079e2e3a0bdc6b702f2143424f80db0d721d2428c88b111ce072c0bd83c5078217ec1e58c212aca0f5c54e45fb8bf605fc619417b81b6024428c81cd1162200c05681c511ce22cc40981790182143435c874902f635fc1e08ea91bd23a4475084172c6e1864be78dc69aff1adc3a3863b0d5618fc39a8d7f1ada13cc23c8da9833e15da6bfc1a11c5258dc0d18dba82f71adc31d86ab0c7e29ac25c981508ea154427985f702f636a40d0898d1c4238b46dd859b024a58d46bf4da99c3e18847544d7f82b2386a5f3c7d502d9104e3a3873b0b563b2c2098ed895231f54a304a8f8c7618fc25b939295173b7c765858b1be9255e1c5886d9daa13ec76648499bee21242c085851bdd2126764858b1be51eee0b295f88c630144089876889db38bc7148e270d621aac4ab44139dc237d43ca85872d1d0e2e27f85011d8d00460088dcd09da38241c581911c450e2e1c58ec3082607046d4438b89da38242098da907161884bdc8e23037237b2276c4131b520e2c27686210366388a276c4131b520734761441389da37b402780111b9a104c3dd44ed89da3af402780111b9a0e2c760803f021618c4a018ec3010e024c6bf884901c202b440588b92d363ae425a8e3089db013c0088dcd082638241c586250c3e13b471147bb9c121eec0d88e2287171eec711886d1c120e2c545486d8f76388c0088dcd033221b2545c62f0f773b040088dcd0d6e1d1c35c87490d5606740c8819f0bd613d47048e9507821eec42487b5149b32040bf8c268f771cec35887bb0c463abc3e3841692af1c3c4aac7950e060792436c4391d2921ae39d874700a201542d54857809e56ea40ec10b280518c608597a0856b013c20942878c7a18fcae9413d90065de2008c011027a39dc08f825b04ae398cb5a8e3880230a1c75e813d1cee05640088ded02020ad46bf881d02462054318883301ce51d47318e4f3152091240ec13d1cee18ec320831306360c6471c8e95055208a215ac0111bda04041438ebd027a39dc0ac811f01c218c4091831b056a38e2318c049027a39dc0ac8037102a5db4a1a4011850e3af409e8e7702b200dc0288631103a205443580111b52011c3fa880310ae38e418d97a30246382407f886d0ed3190431f803d0ed1215e1438ebd10d600dc318813d1cee05640088da9008e1fd4401881d102a0144320863f0082215c189812301fe040c0198e09012a21b66bf963d3009215e09e811f2d6a398c0238e7702b200dc31d864127b208a47278ec50506215a008c2871d7a21ac40e88150c62014409e8e7702b200dc31d864110da398c0088e39008252dc704810302460c4c18c93d904523a547278ec505060aa47198d7f100611fa008c81d102a21b473182871d7a21ac3188051027a39dc0ac803706365e8c0918e09000e0044a5b87f5007a20bc6bf8289040921b609e8e77023e5ad471c97a32a423822435c0d301b60384a33481d850e3af4419881d01ce51d47318d631c9d20761438ebd0c6204f473b8159006e50d40258e4f103a020ca09481d806e0a1c75e8631027a39dc0ac9435009a293475c4631893612ac24f970d1d7d0ad6b5a843d1cc50a1e09e811f0e921cd4143833f2d6a21ac7314287856a38241438e23071706cca888da8850f04f473b81590c7a1904143838b2e3e393a143c81d1c72) (q (ReplayFast.packedGroup 6 0x2b471f8e552c7220140f5997a814b00440218ad9151e1d1c39a84b7303a15dc0968b25018218fc32080510066021c31d847509a2154405282b51b6a36bc6b297cf095e02b42bf8a9d0b710296008804300a22a3ca8880a48183004456c84b7303a1d1c39a8577025a18fc3208043164a014431d847509a256342a88a8f016218f40608c97014a5e2411497cf0afe21b447393db1725239e47380d7008e2c9cc0288050ff2057c54698fd037e3aca593c8e71b1636146b7815f16f92c960088ad9096e60743a387350aee563431d863f08ea2a3c02186b90c822c940608b2704524314c01965e964f02c406b863d002212dcba0938517262e44ba1981d0aa22a3c4738b271b1636146b48d811ade161c5bec2590ff52c9e0088a8f11ce02c406b863b0c7e12dc23a84d1300a201443687f8964b18f40088ad9096e5d049c2981d0e8e1cd42bb812d026256342a88a8f016218ec3208b27056a0664592978904512c9e0588011151e12dcc0e85510e8e1cd42bb863d2e824e145c98b27008618ec5be8b25218a02925bec0b101ba00d431e8011096e5d049c297430c7618fc23a84d1151e010c320804f01de00cc042808704962df2593cd651ad20ad45934bc181c603746b94b7d97222df25c9d4251d9212bc7674b9182be05446f94b7d8fea200c0568d69164f06c46b54b2591ce5d0c6da8daf1b2e35946c88dab095e057c12c80dd15c3161c3fd4ad9816207843174abb809a012c7284ab998423b2a546c15f02ba39fa473c039006a35ba436c24b2826529a33ec0e52f1513b676e97931d9d0e2e6fc84a31bdd026e049809b0359032631e976f0cfa2c2c3428bc08163032400887470c7618fc39a838b1b2a013c27684b7151e03bcc0e84751ada15442688e2f10da239c1418a8d1c5215dc15a97651bf6386c04580b12ced2a7640388d4951b239c71780430d621ae43558a6b2e52386cb5a87971c321c4457048e79c5e1ac431d86ab0c8208944d182691c321c4470d870511cd21b627680ef151e38544368a6b12ab547c0d3486d89da38bc31d863f096e11d4268981d0aa22a3c6b680ef009e010c3a3863d0e6a38a42bb8795056a37ec292808b27b60794ac681310e0a19f40428e1904c609ac5158e1b1a7e59dc10180b181622342276ce27009e010c35886b70d56190431f8e2f09da1c3c3818a6b097260546dd8b8f09e615440748093006603fc4368e1908da386c473c79703c921b62688e271c5e12b435b863b0c7a039c12e851f1166204c4498127024a59fc0a681591bba021470d8e3104ca09a45158e151a7a1a4c101956515b12036381972a871700441c5862514d62e3cc0a86b70d5613cc31085c128a2598c28dc73b0d621f1c0b68a911b650e2e008851b071519f631e97512edd146e008873b0d621d1c31d863f096e11d431185252ad6344c3e3816d0c7618f45e387d528c23b6c77187951616354a1c5c6b70e8e18ec355863f0e6a0e2cc0e84750aee0674279438b8a360e2c6da451b83d2598c06680870d561ac4387849b010601bc0f480430d6e18ec31e86410c7e13ccb1d8479033e04cc64a9789044e5d54179973d1cbe2df45448d5287171aac358870f1b5e25546d6417b8f2a0792064c0110d621adc3a4863b0d5618f4320863f0e6a030406493db02f60e2cc0e8479302a020c25b85fb3322517c54e9565034208941a097552e7a5e34ba9438b8022030428d8a9d0e8e1cd42bb863d27b60e2c310886c8bf73b5c27d8ece8a371d1c39a8df700222a3c06080431b4a0044535863d27b61d1c39d85ab0c7618fc25b84750182188c424852511ce284c3f18a1682f718f49ed8e2509f614047138e2d0c7618fc25b847509a22a3c6b69805100a204cc0e85510e8e1cd40bd8dbb0aee069cb3f97b91bb905ee54784b7303a29ac7148d6d01aa00d42fd8e2e8193004431e80c902f64f6c712417b802218ec31f817b096e2a3cc0e847509a2108c6c0855101821d1c39a851b1bde01444738df68a3760144028813038a59fc70581911b9d05ee00880c1153a05ec35c87490c7618f42118ecf1b9e2a345c784d1032602f40d08e0b1d320f0433e851b199e2d541e88aba8cfb332455c83d11859146e01b84ad01b6011c33c867d0a36056c76481cd0c423b32211c63d27b505ee31e93db1d8d0326060801102f603244068423153b067454e4423901a3b5c251847d0c7a30ac7588423164a2e445e48e5305822c9a5c8c24506c207446f84b259d623b5c358863b0d5618f43898e67057e2c9459386791651108e7588e7d1722108c7334b919cfa374476b87490c7618f439a96b51c7a0cfc18d8b93172219ec5cb4c2b9ba21d2431e86410e6a30acb8f8bc9194a39f4b5a8e3d067e0c6c5c94ca58c7a27ac6e88043123a12e47688d431afe32926a1c7470e6a15da615ced7008e0304733977504ba30ac6a18ed102b635fc6f696a91be203fcc084d7f8ab23b4a6a1d8150aa237b46f885c12c6930ae21e8e7c901b1d1c39a84b7303a37dc0b5880d096e6074547847d0182010c6158d43032204b409980a500da0e6a6a1c63d1cb63a2c6b18e7b025a27ac6a14c2b94d650946bf863b0c7e12dc23a84d1300a200c40280d5006a607402380430c82372ca3994130266089ca5387f51856054c6f94dcb808e0304036824b0fea30ac0a98df30216) (ReplayFast.packedGroup 6 0x36643338d3f0f2a36d2022c0d72e3a00446d58005001636d4320863b2c4a365c324803d01a618f425d80b11b2201146cc8667145a518cc548d9d06963022058c4bb000a035cb8e80111b56110c0058db50c8218ecb128d970c9200f402f80d30e7618f4028816928c602146ce82631b32199c66280a511166624268852f0c3e50bc44b8db302da183424440a583d6017c02e883d106a23b411b979707061a42022c053048a518cc5440118c7a18fc661400b9aaa598c5e04005816200440528a6b008a2a3c0028bc10016055c5c784d1302a15440648811050a0494b3f8d73018203fc6b48429302235ea064c0b101920e7c2208343016200140088045151e2f040058157006e18f47228e3309464f6c73240c1800a02c40608d72868702c400284411cd90a1640188112b5a02b2022c0450193001443640458d56032400880a514d62e3c35b84f3008a108c1428343009a127c1c54423800a18f4320824b04865d821c5c0b10016055c00880a5302a15445468ded1c2618c46fc4285808a0e2c24f804d014a05d43558005019200445358b8f0d6e13cc058800b02ae1344c0a85510972010c05d93b7153a2a346f682851c0218c46f1438b808a02940ba86ab000a03240088a6b171e1adc27980b10016055c26898150aa212e4021863d068602ec9db975f050a17049c28e648687004405284b901623b3c2cb8e3113450a1601b84ad0e0e147c45988132f6d011605281750d5600140088a6b171e1adc27998150972010c31e8e671dae097405d93b71ca6012c14284a3008a3b1a142c0b10022029453580c90d562e3c35b84f30016055cc0a8551151a37b470686311be1032600280b101ca038c73340458b824e12005c011014a29ac058800508823702002c011014a29ac5c784b900861adc355828509e603ec0028dd70846373c005825f04a6370cbeb8dbe801702c40028011014a29ac0058dc302ba0a146b380dd006a1aac5c786b709e6375c07d84d12f8e2014c0297e11b1a547c6dc400b81620a1400880a514d600146b380dd006a12e43558b8f0d6e13cc6eb80fb09a2010c23694631b1a01440228055300a36dc6e7880502a25a2a002c011014a1aac5358b8f0d6e0a1427980b10e921cd400280dd01ae362c6b2846d2d6a0cfc6ba8d6f06361494064400580220294c0a8551000a0d0c5358b8f09a2202c43e85fd0d5600440528a6b171e1adc14284f30e761ac430f87c717cd001600882850c7a292c4c7800527b63602002ca4b131e21bc05881570022029425c86ab14d62e3c35b828509e61344c0a85510086205cc0280ad010e001400596a915b206f41c580511c62500c0898e0a871718f49ed838a95b30294008863d15b24f6cc258e0a95b336ac2cb8db29497004405286ab14d62e3c35b828509e61344c0a85510162362c40b98051c26612c6da49a39dc606f46fc498f809a02c40ab80370d5600440528a6b171e1adc14284f301f61344c0a85510972010c251886f1bda1fd4b548811001604a405683131ad25ddc0288d6f28c6610c6ba486f8d5600440528a6b171e1adc14284f301f612e4021825f04a621bc6ba97d71ae121be00880a514d62e3c26880b12bb20a0c4d18d63294d0d0e00880a514d62e3c14284d1302a15440588dd51b0e3b84211815701ba3b2c02684a3068602b4aec800b0506358cb5489a3294d0d0e00880a514d60a1477084231d96128c0588d8701ba37540ab8037302a1544402880310265f1c719967f04be37d41a18e828847108c008481781ba59ccb0397e0850b263c0cd86410c7658940088a8f014a29ac5c784d1302a154405880430e8e1d2414280e50cfa3b4c6e88e3d1c1a013c0498d6308da59cca018e531cfa205c40c811d063621f40b485f70ba63b5476b859b10de0d140a44285931e066c00880a514d602c41428db92cc606cc6c6428581e65d8c4c7819b01e6190431d962500222a3c05284b90162010c5259463050a2b640d98ddb0c8218ecb128011014a29ac07980430972518c4c7819b1c062a3c70687490e6a0cfc31e81691c6202141318dff1c16384c27d978495b302c40ab8011014a60542a884b91b3a364c6d68d971b22095c7188dab009a127c5464285816204dc1424a4b8162014456c8285850a292a56cc0b11b2206cc6ed498f81e6190431d962500222a3c05284b914d6010c3a4873506822b64592846d28c60144029805517222f246f78d911bbe37a427d831d131d2f260588011014a29ac5c784d1302a1544b3f8815103206e4419887d1b62365c6cc8da12f060f5c2fe4b9181622df66d681b91be12c9e2519434964b39c40584ad98022029453580f3097202c40218dc715b20144a318b2495b302c400880a514d6371c6db8ad9164b10c46e14ad9816200440528a6b08da06e46c64a9d8c761904bb09625294d0d0e61494a72ffa392c20f8e4d04961ae43a4863d0c825c7c1a198fd06ba529c19783c108212a3608196a88ed31564bcd979d01fe1da470948e799be3382469c63b0c7a1a1433f8a2c903b014440e45198956146446985b890db5c8405840c1887635d2052c0b100222b6454780c1014a0374a888d64814b00440218ad9151e1d1c39a84b7303a15dc098812d164a050c1a2863f0c82014401980870c7611d426880b10c7a0294030815f151a3614bb2836127b6)))) (q (q (ReplayFast.packedGroup 6 0x4b6c18e90b0992f08cc461405f80be40ec82084f9207121b6367886c98e718cc5f38a38985b0c648474c2b89b64ad2614c1092729032618b80c898430104021995498130bc41594be78dae01040218658979317c43ad86d127ca242a5e3c4590bea2f06ad3949327052e460248dec971f1b5c32c4b258de2595a58bc7db03c92b663cc879726cd206e024881a955300fc021857a951f1b44a994a8d839a07148864a6b9fc607247d245ed8bda6242525d1d3063a47f2516c74b0af526c6398873d0af5268e8be9615220126468eb92390c9248aa4c7d7190bb1246e30f84ee91cf3e1426e934c875f14dc1fe87750f4a1d441d787b52b29222624193ea90df26c434d89c290db18cc488884129b1215e3af951690931e3408482ff0ecd20d62fa891a902f11649c1467db2ee67dc49b95da8bdb042417f99de89e3601427d9968892b03bc297446d896269621e8c035008e5d321cfd6bf071759b4bd1434387f20fac58b42b58b9218b40d394c528f504769ee85670ade1d32064c31b217d030636696d880bf017c9a784fb2691017e28084ff26890116005800508aa1d1c3a4863b0c821cd4022805f1bba06740c981a11bea36dc2bd811d1bd215741a18d9101b2378c6fc96251bbe4eac324977281631f543ec8bcc80bf011400580d300be06740588e2701b65d8c6ca40b18016011402f819d0162065c6fd898d0c8218ecb12800508aa0674a768749032e1ae40d183c11c3e18f46b18343002228ac0958b55176e0f3c6a040b1808a017c005819d0181017e022800b000a11543a3873500be064c0cd8dbb1c5615ec2ae80b10183386406c96631b2902c60058e1f1b76011400284550e9218ec32087352c4a38541a082b480bf011400587470e9204741a1839f0e8e1d2408e805f008a02c406d8625018102c63a486b903420f043a386b70bd6001422a87350af60d0c31d86411b1a02c4b128d9b0c4a5dd2058c005068636c42ae81a11b4200f43a486410c7e1cd49d583d11b2d017e022803d000a115435b87470d721d2431d86410c7e1cd42bc805f2c4a03241c5811d08da06849d585eb078202c46d78d8d1b6236846cb855b07a30c744c88b77173e2ea401983d10be602d405b8aa881631d24022805f01920e2c23681a10e8e1cd4320863b2c4a4eac00284550af2036c06080b11dba374c71f8ea11db2192418e973e8183071470640b18c82011431d96250e8e001422a87350af202c414380c11baa36f4bae8dd70aaa3372060c00508aa18ec2ad80c11d9e3a6471d96232ee5030608080c088db002c1cfc98d1bf50e2e320863b2c4a1d1c00284550e6a15e400587490326066c7148dbb1c2a387c1a0855b056b0c74a768ba08193011406987470e920d0ca8f811c80bf002c02f8e191c5236ec07381011c4e004471280c18b0e0ad202fc0450e8e1d240c9811d0686017c0648daf0b0e0302064c57f01b603647338e69050e161c73240c19b3636ac064977480bf017c06080d91b1a040415a8dae868700f4320863f10ad0ad602f80050ab65e6a060c00508aa39a46e08eb702025e6a058c73b0e8e03042d54045808a037c070800b000a115435b86ab0c7a02c415a83430c4a0a1c30f8ddd1c3238947158e2d1ac6162c26e8a2b09ea31ca1a1c0df01aa03846d6939d1ccd0ad600284550d6e1aac1a184f105690d0e39d87470c3e00442d742b58b82001439d86b10c761aac71386210f8e1c3c76b834302d902c602280e1000a115439d86b10d6e1d1c31d86ab0e6a02c42d585a90c3205b400884f11dae1c3c2b983428163011406f800b000a11543a3873501620e7c2368495056a37743118849071637d224ac0050c7a38a473486231ac6212476c963909ba31ca236c00508aa108e35b86ab09e90ad606f80d50016016c02f80050c7618f415a8e191c4a358c2218587145612246398d15111e116446785b8856b001422a873b0d621adc3a387350c4621243e385e50ae605b41228edf1b620014ac784230ab60ad46ea4423800a0724ac785551c210e7e058804501c2001422a86b70d5613c46f88ec71da2161c768800508aa1d1c39a8ed3071715cc122c4dd0aaa3192058c63d0c7e1262022c00b1ada01146c082451b06036c0588d64848b189406440b19ad201146c080b1000a115439d86b10d6e18ec355863d0c7e00442788245096a12543e385c102da362c387834399f62f1a122c00508aa36246b4873b0e8e1cd46c285a90b0a362c0e48d6b056a33dc2bc88e68163002c6b680d30c46360c06d8d652a3e02c46b540c9850e030625997408163034c0e280cf1ac901166b4804501a607240e98d6b2a3e3592022c045000a110c6b4800b1ada016c22a8d890162360c3108d8719ee361426a8587111102c66c4800b0c4635b2022cd69001635b4022858b0b0e02c46c44045800a110c6b480451b06036c6b282b51ad603040e48d888183002c6b6805b000a361cc1680b18c423612022c00b1ada01146e68d8b1aca11f439d87470c7618f42ff85010b5e32bc658867b196901160058d6d08fa1cec3a387490e6a0ad46b586231b1216bc2f6800508aa1d1c39a8d870c4a174c6c285730aaa336a005c00b01ba035c6b295112ed5002e005971d0cf9002e320800b0c7a5c7c06b971d008a36bc0088dab000a002c6da86410c7658946cb86490c7a) (q (ReplayFast.packedGroup 6 0x9a41af97ea99f71bec1214cf7802e12eca264cf1810613acbd8821d08f514660aa858709f6146234bc79f0d2d337e376975699bb1e8ca5c428581ba0a123ebc7d50fad3316300950e98e70f3cada4c5188024dea433c74b10cd308620093908e5f00e43974c158d9a6612457c75b115d0cd634e833498131dd497a44818f4612025f3c75b19e101ce0268072856714441594bb58eba6232406c50d10192e3e3598672880b1bc42024aa98ebe5b5a538c6ed2a7507f636681fc94c71b34a474a5f8c0a56621fdc3fb2a59276e1e689da94b31b34c6f4a4382124eb24c9c14f132528f6126980094731e14afe4a358616666a517c1093365289e084957a94470424a344a1f82125b3219dc10906750d060848340867b042419e476b82121daa399c7330e6a1cdc398856f066d28462009936940b1e8cade49f78eb667da4f9c7a32b4527be08493aa93db1e7cb4a49e1881a68824edc7612e91275e36b98628dff1e8c37f400182aa000235dc6b70d75270e01d97bc938333ec00249bd82125b9a4cdc6c93299264e08081229313005cc4283db021204cc0c49395042a0bba4c2c5370b22572445488c893030df41ba8117313d25ae8e3904d038a45b24b3c1b31f75258e0df81d1220d23fe79d923709ae48b2289c4bf0a260314283486f9e3e136c8ae47f7837e06ec7de47ed92165b6c9f1466986d21d321cfc1eb073d0cfe084833e8c37166cac945a385fe168a2f6c0c70dd2142c28486a50e12567223fc28b08fd168e3c695b080e7128c03944df8c92156c5d044c98886127422f4477806a03843fb4351894a00ec072815d0fe90c7e3b986e7090619fc33488ff0a050afe99c903309f64cea15ec4a5095a4d2a159c4bf0dce140a117c2bf057a4a3203bd0071fee0aec819407584e20f24ce2407380725842038c109060a0d0202fc8db27324e82021c0172b6500feb8f8378807b005c0289490803b1d6c2f893e53181006e01584c908ee687a00cc6a90d6a0ada00bc01700e2261200bc03d00321f7c00b803f003a017c02195770df200643cf8a350c661b2c00d87870f8e17fc30b8a23271627ca00dc01b00bd00fe01f896700e31f7c00c405f9ab2006201fc0190fc21f7c01f81e480831044a29403f807a0fd400c87df05a20f5c00e801b0f0e61d44f9937b1445006e00d8411003a005ca4e873f0c3500f600c87df0036270200ecc511a9d006e00b81092965006600b8109007e0104a5889c30032006c00b40198f4a298c00c87e314b1006600c89e1003a25ac36a8c5114e21e1c4c48c7330ea289cad189f6803b00744c98a590db649ea00ec98918a229c400b82cf176a264c52c85ed078a0f6c4e183e9003a1e1cc3a89f726f6289a00ec017176a17b41ed801b94c6042430d886f0e962aa4502401998a229c44c98a590df2633c00b85ed07c22ed200bc071002e010403a822f0b46033402f82f10032262452c89f713c2308401e82d7147201dc4b54019845e017c00c87e113ad0066117803d00321f844b14019845e01cc3f08c2100e201d411782f1002e03342d180190036007402089ef145e305403bc203018e3f9a01ec07100ea08bc178803d00821b841a882b280bf08bc02f89ed0fc227da039c7e11301017e02f822f13021f844c4405f845e01cc02f89630fc225aa02fc31f00e208bc03a807305da01dc268852f1336005c066801d008609bcab3849300be137c06387ec935b140495d47ed807a010477b8fe90512400a26fc6d5097e168c117851109aa296451e879f0eba0f64a0887b6863f01cc18f899b0b4608bc2888a5912c61d741ec86190c2e28442fc8a1e863f17fc0638071045e01d403982ed0dea12fc03b84d10a5e005c06685a3007e00f4020804320763bdc7f48f9b135a400c28384df05120c7418f88a52b9a25aa039c6f5097e01c403b822f09a214bc00b80cd0b4600fc01e8041008601d44de80c720763bdc7f48f9b135a137c18e831b063e404c03985ff0a0e22943f687b705e2400c16b8a5880e7266c039878713b61f1a039c07300ea0e424edc6a9181126f60638a43045e144452c86d10b461d743cf86f5002e01c4066804313b626f417c83cf04e6577ca22887709aa369cb4a4a438a2208bc52c86f513360f940639453148628f42ff86190c2e284450f84830be6543a521c07100ee08bc268852f1336005c066803d003a010cb4f849300be135c77d84f91de9276e038822f00ea0bc41ef991e935b00f4021903b09ba3bda4cdcc5114e208bc3f08a5e932f06fc0e890fa93271f8c53145a3845e264c3f0899a845f08bc4cb822f0fbe266a117cc511a9e01040218b8f00ea01cc1cd8cc50fbe168c521801b0486261437c8a35248a26b44ed89c12f5208bc1f4827310ee1b6c4278711059e56744f949db8f0e103ca4b45a3930a0f5437c801b00ea01dc31e8be70f06526c3388a350482276c49f8937108a4e64c3d97a912ce270436d93b9081e4dbc18393c10b460dda4edd567294a185c4ed920b144533160208043198a2e3c51c4cc594c60e2463989890df201d4039839b198a270c3d297a904e621dca2f89e113ee1b34cd24cc5931233144b586db29413316020828305a2080c5da924a981301c401e804100ea1ad437c8c08845f28d44cb822f12cd0b1e13982c6995f4824220929e994b1d84aea40c98192) (ReplayFast.packedGroup 6 0x541419c400d859e0dbc21e800d026e0bfc1bc95830e7a0654ac691a30c4a07243108e7e801b0dbc21e927f0aa204cc85882cf1d2200349748e730821003600692db038e06548d1400dacfe203c41b834d057608d40e3800d2346064c7b0828b01be398a1b7c133083a41a47578133083a41a46ec8dd705fe0dbc1ba95390c4a3a3638490d8883b39cc1898551087a10747464eaf82ca68fc0a44e8d82123a2c74692e9227e05941b784150292050c3c296bc86df04242d1836f1cbd107616d841d05c24b6c0d081951ec2468cbbc8103100a204c0934e99a10a2e448874669823a04243344e95853e6432748ce911d2a0974127927e9d2b3a449378253253d3a46128825f04b649d2740c319063a494a1a8c0471e3a453c8ad91530112097cbf1880306a137061838dc09cff4a7497e8707261137fe3bc8dfe9cfb0c3c4334e7b8982631273bcfd722f6071487f4e75a1d645f40dc8fc89ce339c40e581b5038e3e92738c9a3036606c47d846698b2a19a2546ca6b151a06c40db8fbc94d739c45468a6a9ce33f0487181d3230939b621f8441212939a679084fb1dcd399626d84d7207d37862868e651bc24d1a732c4db09aa3dca731ce81015534060ac96a897c318843e3424589ba1554122813b17c10b56119860f09060b52432c5372a6e218a42cc1090c7a1e2cb6543558d7e1ad430b941485ab031c37a835505aa219435288588417013c680405d932620544038833041a082c02e800d015515e624895530a8215e272fd6bd2df516ee2c381010b752a360d98a8c9cb73f0c8bb81b921c939562418923118a4faa729c13710e206c40dc8fce9ca348ac26e8f389c9f12ac2df4e4d81da0212725ce4b1e12037c84d4e4b81c2039c7814e459c8a392c726831b21ae136c86f4e4da60a136c97e4e4ba4ce136c9354e459e1a3d7c18d8f42977f1d7c3b18bbe9c870a343248ada9c7f38fc3848705238938fe8c88703232938ee2418cc489bf0c7426f4e39807600e401a8f3e9c6708b4ae34e31a1e606e47e84e2d8c9212a4b194e29a4b64b3418d90b29c4b06346b983c29c47132c26680329c430c0c112492784661bbc203827305f654044934add8a6e10d256dcadb0fbe2b7270cc40f06f5385e13984030755385629a84349c1b1d342b9845500093806b6888e09bfb0fc417b87a30a6e04ec49188612bed37ee78b81b91ddd37de0638cd6948b65d45224df3b49615da679d62f17761d8c6794111afbe17ac08881349bdf09ac13482ae9ab703dc14e96ea9a9f13ac2394b178e12039c28f4a6981c25f82523c2db05a22c622ecc60b0bb1290617f833a8fd700dc0ab80e30fd528ce6ad87d9162d288620196169403099c19d485f90be251a375c6eb2abd27c61309962812f025c05f423d847a6762110c3db310a09ec18095d10dbe08840cb82b693b31e8cd0549bf89d602dc262499581ea14ba4c1c4b70a5d2596134839092a31334bef489d8a5a552a238c6cb1bee353a154ca61055225941eb86d3113a28844a88a0108e21d643ae8a33132a68fc50a86052a2638044ec447194c20aa44b283d7113a28844a88a010da61f5453484710be637ca238cdfd0f6e24fc47b889f1bde291c519847113b125463ad85f11bf65554a93489d94c2254452087d514d2383430b8ddd142a624c01489f10932260c0688e0a855325445308a410faa29a444e8a210c2e36fcc4989bf0796383450a89f109320aa26fec03b1bfa4c62706d81714d10aa601a80390906183c990926305523e02705c483208d227653087d514d222746f9c9d9336223ae3f081e4913b254401a803b0da217cc2608df309ce280444e889f11d624fc6f78a331b9a26543ae8e0987aa1eda703c52d05ce1c5a701c3f105ae56e26ffc6110276505c6ff4e01aa1a4fa45234dff8c22102a523c035007613042f984e6948329045234dfd806a00ec01b8f790346432a6fdc53532ad37dea498dee9beb0634bef4a418fbe29026f9c75b0be214d4cab88bf113e00d401d86d12c0137be01c803b0eb2193a5b9c3d507962dca6f6d783063a20cc40a89929bc71df424186ed0c02130c29b939f0a0537869aa84d71efd20760aa815b20cd005e00b881c9a03005c6804c95802e32526efc017287d377600b95e289cb005c2724b51802e2d426edc01732c1374600b99269b9f005cd324dcd802e599a6e5c017281d131600b84c49267005c4994dc3802e62526e0c01729d536fe00b99669b7b005ccdc4dbb802e634a6dcc017274936de00b989693ff005c4ff4db3802e555a6d8c01728c936be00b94729b5b005cc344dab802e5c1a6d3c0173099369600b98369b43005ca314d9d802e5c5a6cdc0172df1366600b96c69b2f005cab74d95802e55b26c9c01726ed364600b95c09b1b005ca744465802e11926c0c01726f135fe00b94049af7005ca3c491d802e24726bac01728a935ce00b937485df005c1774d71802e4eda019c0170065021600b808495c305545704c2b9ae230ac96184d7256d30ae26e8c2a9ae33d3c7a584d51e9135be5388aac9adb135c7924d6b9452286c4fc8a711491270e0a989c288131be420c43ff87fe10242018bda9acb028c2674d558e8e690c0024d4f8eb24f7a69ec7a733a534563a3873d0e861cdcd044989802e0f6c64a957106021eac0848133131239cc61485770e9a))) (q (ReplayFast.packedGroup 6 0xad42e5839905fe172408481331aaa3dcc04280f50c5a3cfcce88a1f0c2e150ccf542b589d217242e580e90dfa0c8c00685bb033653ec38182b51d6f38fc8f981b320050ad62dd819b0b96172409981090c3e3adc07a82b50af65f0c05f80230e96544c112833e81d3013c07480849d7f2a3472d45bb826606a404a85ba99f7590cb1f9002969b47cc38191fa8ff7428c381909a8b7704cc08483392b061d2c181857b044a544c2348edb1b010dbe760836f1f1d13a6099958d0e962d346ec895307ba092c03f807b010614f42a187430aea5b140848d55001a154437e862f0c563e440d3984b2bf23cfcaa9852f031e13a467d983d0f8a1fec2dd4519a13e426c78184db0a311fee725900b200a3bbc3fd8faa9bb3099c135833e92a704cc4a99582969b2d34ac6853d0a8614c409985752d8a00342a886fd0c5618bc2ff8dd91d6e0f141ee81a7306605e4afc8e792aa6063c00f8db919f63afc2ddd1f521f647ec8f884af0f2a16ea75fc7e30fc210b469b8c57193a546c5744cfba0b241e40dc8f94969b1bf40998f97035e4db41ee83c5034e053403c80812b1a14f42a1874b0e8615d4b6281091aaa003418985510c5618bc73c8f3f2aa614bc0c7954d2a2613a4014983d044a33ec3e2833f02ce2d3475f8129103223647cd92af225207448024f9b895e5fea75fd091210e4274781905920f2426475f824d007203745704f9780f204cc2ba8f918dfa18bc7c4c4eb13053e168508f950a02426275bc4b71d6d01ce094807310293e0e7e990fb03a647e27c0d8f1280d392e4cb81b92249146684e909b1c9641647ca851921313dfe06e80d71ddd3de687d81b31f553dce099802300d25974a898d809e931f843ed8a749e8f079c0f480849e87698479f4b4d8fc61f845a68d3718ae314466a4b4d96562cec5a18a7116993cfe37e8a3294ff0b6c16b8a7e9d6f03d475b4f3b85ae2a0a786c2d714f13bd683f906303723e6a76dc0691b493b5621b92929d8b055c762472f9f2241ac0dc905488ff03647ee405d860a1d2c05b8464801b0b3c0998551001a017477a8e3f1daa1c1418982bb1d1a037c0818127102a201cbbc847f05121cbc197870926513b56382870900ba3b540d08eda9df7015425880849deb3b5402e81950e0a3bd22d1c7bb0226168a77ac7091db5168e2d181429db710dc9944ed580ba11049d84ec99f9a2b9e0dc90ee932768fc08482352c6a0d841b289812cf1254e13483408ff712bcb07472f8e1249a2328c5872f350b760298ec880bb0174312865100ba563429e81332a7215d407c800d02e212dc6b895530a863bd40ca81a1065e0f741f083130c461cbc38284b71ae2150c29e8ef50626154437e8993102a20cc3fd80df05ba3d14b138f468ff715441898543096e14f477a8d712aa615043fd804f010a0e34d308ae68ff7264c40a883312a613443fd847504aa190c106979705123d1a4c9c1291326056c8b74953902a201c3fd895304aa3cfa4a9c28901651fee7f79117038a462a397c70520d24374787908f212643440aa80df0512128439742e1808e3ed216fc0d901be3baa032d187221e07147f2405d801a194419781330626154437e82e112a6017425d852f01a603d476d84410e0a476c8878f3d04aa0a240328b9080bb254c1709a3f001a194419783dd02660c4c2a886fd2d8a56342ba85410a8612dcaa9898308ea034c07780f50c86069c3fd82df1d8a04a440a8ed523b6443c79e828900b93b56762803704ba2c9c9198ed522090b7e0ab812905b60b7c40a818f100e20cc043820d01563c4c0dc8eec92a70b84d1f800d0ca20f8437e89530976187c29798ef06ca0d7477d495382ce5634290c54302890b86d1f800d0ca20cbc09983130aa2149c2908953034e3c3479d81751ae23b6c22082e10e0a473c74c91db1e7a479c0f598349db7110476d444faaa61244227857a9e770034d1f85270a4204cc4a981a71e1a13440848651065e0c4c2a885790ff60b843828f4323b6443c91a923d04aa3cea7a1c15702520b6c16f8815100e576479fcf8b1f063ca479dc4a117211fee38287fa95c3012457047fba10a41a486e8f0f21a2423c0718ec3009200d4250858704aa1fea786c1671d5d254e32881330212066c27585750af6187c39e800d02ea0f741f081330dfa3bec20b9a61071a254c15a4efb8f962b9e57387d529e53bd601e838d028d3b6e38290849dab12bc5c84ecd838206e48ba4ec99b4a00cc0f883409d8b056c0a791089d8705440af90649d8306e40df905e9d7f12bc25190ce9d7b06e40df915a9d67621c05a82ee8ca304cc37e800d1d663ae40d680f902e20b3c31296c52b1a15d43a585410a8612dc1a082690ca20e64be1818f30f25334a7987d315cd254e16d82d712a53ae607c81710c4a04ccac685750e96150425b84eb068211d413495ab1d6f5f0cc044eb38e0a3ac621b844124313abe01e838d0839376609981af03520254ac685750e96150425b84eb3012574423a4b27809a2c9a657c74b2b0510760898146801b1c14006436f83763e5a006c2cf001a10f46574235b47e3454ac9958c801b04cc1898551001a014c21e90b1046a06840ca8f6123464c1c06f81030116049c40a88072ef25f84be0828909b64bc49d492ff01f212dc0f38084846b04ccac182ff04690aee3848f88846b) (q (ReplayFast.packedGroup 6 0x3ce43818f3c80bb01740d981b11f1d017682b81c51f2500369e0954c800739c473a81bf03763e8a000c00307c204240998d550dfa07ac00680f901d201740d68def02e21894ac685750e8612dc2d18085009e0bc4000400d83d6000cad583e10506003409983130aa20354ac68575164e1d2c2a0853d035a254c1a095830f7608540b881e91df6026c27483d10a32651c75f8eef08ea205403788072cfa0bba274c00307c20354ac6874b12a607ac37e81e905e1026e027809b05dd03560f58003001a04cc2a885c90c423abc3fd8e4f1e8e014402784e914d2064c71f8eb7038a0352757c1eb03d2000c1f081330dfa148417841eb800656ac1f08133035e07ac5934e4f87c204cc10d89530a42610439f87c71e7d2c9e05a80bd07c204ccac685750a82150c16e847500de3aca0f5c00307c204cc0d780b90b9617240f580850af31f8c3f08a6683d704cc00183e100da086c4a985211312610439f82ff2bd23cfa093c57b1be660fc04240e9834207aa011c0e100464642001c0e92c36000a06ad4f5225d008e070912703924b12001c00301d204cc37e80231d0a049c0008daf096e12ec2ba400181f2003409983130aa21894ac685752a721d2c25b857903ce188c7a38efb00a62c9cac083451c9e427482c90a31f2a42648488f8501aa094c0004e4f9dde205440c880711b21bf429784d1300a4014805815b1f352c9e7398eb88af3003409983130aa23c0c7a88f4d1dde056c40c88d91f35049e37e80e900463a14001800d026604241898551024e06b478b958d0aea1d2c29e95830f7605c41e88ebf0af23bbc40a8819100e236472781e91df63abc59392c7258201847cd45798aea154428c84b10af1393e802900320163eac255815b17221a3472743d19e063d447a58f4d07a23bbc256815b0d1a5d2a78bc1330006049c0d686fd01d2008c742800d0aa268fc31087bb0ff629a4274ceb709d2449c0e992c49d7f0354070900289d33abc40288132cfe1c0c89741278dfa03a40118e85000604240998d55001a0c4c2a88195347e079c0f481272b1a15d4a9c87431df6397c28c8eef102a201c5348ebf1f86400c80384db09d13afe75f82352321049e2a885c909ca021471f87fb14d201440298103024e3adc40a8ebf164e4b1c12992709ddf59fc094815b22513afe40a8807300e159689581c5232508d60e29126804703a411a85650046254a2b2c0e9046a04240998d5507ba68fc31286232b1a54e43a1874b1cbe159419f82611d730de47a14565871a3d0a11ac0e9021204cc6aa823512a61cfc3a583012b1a18845f08f3e8a43099c1358338846b092c041800301d204240998d55001a0c4c2a88195046a5634a9c87430e9614f46ec8e5f07a238fc3fd8103024e205475b8579164d0f461e88f02846b03a40ca83dd0496000c08481331aaa00341898551347e18842908e3f0ff6040c0938815100e29a42748c2b0aca3cfcab38a1f270a3adc11a8b269d6f400c381900a964f201c01b80d51d5e449c0a78b269d5f1c0cc0392c897c3287cd304a699ea21c0c7a545219bb21cfc17f8f4289d36014534900287a33bbc7a88f4b1e2e036c75f41eb9d720176ac180238c4a1d2cac6400380ba03a407881a10266079c011958d0aea1d2c001402381d2079c07881a10c42172404280230e7e0c0417f9a611e91000e011846f08d6000cb2e4023810a5f0c01180bf2a26597202ec0e901e206840998109010601b44a9873f0e960174ac6857b30ba087c32b86a917c23cfa074c13301d201ec29081a72a3e07aa15ac2b501ba03947a542b59e6203848f941eb826614840d380e900fe01ec04184e9001a0c4c2a881eb2f720f44d1f8eaf05690f46089807f0266376417f8f9683d704cc29081a701d2092c274800d0626154475b8e6d1efe68fc30f82b504ca09a41e8820b23f643ec8ee91d1172207ac343966e9eff3dfc7e980d51e613ade0998521035e0f74d1f8eb686ff3e247e88fb484170dfc105496392c63f727e8c0e101b63baa7dacf3901aa3f727c4c0dd01ca035c77b4f7984220cfa290c0e90a42024c03d80cc9db74a6421292ac8a4303a403f84e90266042437e8edb1ef268fc7c485210af53de603f810902663554d1f862d1e7e564c2d08a1e9db739b40748edb03360f74274800d026604242a886fd1ef2187c79f8f890af61d2c39e9a61071a0de4130833e9f1301ec7c44f79849638fc67d87fb1d8206c47bc4f97b47e051a7c8d1070e06443a7c0d1870e0646027b9cfdd0e063f9276dc07b00da04cc4a9805d1b012c9e9638b2725753b068f991fb21f63afe2568b9092c7258c90f437f837206f4804420b9f56070489640e9826603a40d783dd034e13a40069a3f0b960dfc1058eb78c5a0f1479f87e30fc2185c62b8ae91a46335469b82712c950dfe2e585c906fe39b407e97c32f8a18b4a5e8f3e9cdb1bf41754993a0fe1c0c84245bb82ba054482d437f8b9604246aa83130aa21bf430f9833056a0dfc1cc8f3f143e0dec2a197af1f023e0a1e8d0791f2a070485042b5856a3cfcab385bb1fa63cc48fd93c923d21e5c0ac81290fc220546a9868107a116eebd7843f21590ad6736907881d31bf419184e9021204cc6aa800d0b92172c07482b507320bfc2dd819b29f61c0c79f87a713263afc30f8eb69d7f003475f45bb89d2) (ReplayFast.packedGroup 6 0x1f147c7837f0012471491c81b32095002679f88711fd2135421f84e9001129a63f08fa891d3414c913910f038e3e021b3c7a707261e1c7c987c8862341a4310861f11d20c4403e80ce8623187c834862111d204cc1889759019d0c46834812d0266159c2b7856d0c3e18844749663057600d415a8e3f169a2034be787a71f223a343e1874d07620c441f1836705065c54155977908623c0c40248e99c7e2d34be78e66857729a438282ba8bfb0394bff84d511d217f2746cf9516991fee3fd87051d193e567ca870520a53f2e3848c2a9f673f747e54f3f9fb63cfc0d981b11f6541a631086fd20d21d0c0d3508789ae13c2834c61f0c42069cb319069169a38fc0d99002a0d3187c310870929f93b268348ec89fbb1c247ee508585ae0b22764c9671cce3b22834c7091cb5400e80187052095399e7338e529fbb1c0c9644fcba5861c149b04eb9a4ca3f2c86a4e67836606c43848fb69cb7396c729ce53036606c47d54e539fa6071487d4967a20e3f740e2918090e341a4729896710e108be0e3902e80ef08bc03b8eb925612036b95880d0e0a399a83fc42d087e4a525a6d3b11699415688581d11fc1414e82a91b90362456a78dc4db1e353b3676690531f7d41ee04a80be9db760544f24429adea10a476d5077a66646bc0e69028935b26b48014e21867a388419c4eb9858249ca341d54d0d06554c75c4f439b4a0cf2760c10b344519be14a82a70cdd0b8602482e09d333b047a18e990aba48bc8f78707245541be25c98baa0a706f4829506b810641aa03ec07d00f21732781ce911e061fe2835c07f0b9941a672990f0a0c75a24b0185cca0bf624c7a8441d82d21072149c2a505250036aa7800c9e873d0c91b439782ea0e5a820c1692081416607f986ca0ab06d40dd90f4845f08bc03b4e3da58a400c0e991268d731aac35c82b688c33b5c0228d831c7a3d242305047852a0a9c36050418f4e0514ac987872d794016bac8a1f31dd3fd635499f48d0b0bbc7fa467f8d0a19fc6424683aa9e40122ddc5bb0d050aae25a8496852f0a5c1555039897211d280dc38117dd40163d3992f2a9a4f043374429887610a49704ffb8a7e55acc499980977335942248bb89e770b6c79d49318eca24c27fac765126200ca7f7d7c52f86063a1a6c7652d6108d68c8823520050ab689892cd069a49da14cc2ad05313fa680d913f038a468a7f3c567025a0d9a7f2c6ad32e53f5e8a2932703a640825dcc5410af50326064908f1722445a5dbc6fd17721a145db442f885e4ca273fce7f202607348cd4fb5a53a46340e68ffa884b12a42519344883f1094970841f25a53d2e7da8f4b216e0c6c92e4fd1a5fe49a418d90d89f970c6c97d4fc1834e0a8c0d44fb59e960c6418b908a985b3ed40648c2d24b13ed61ea8fa9ae6a639c6a0420da33641bc8c4820d23893e9e5cc8bc51766378c5d74f9b965a2cf45a78de316893e5e5aa8c3f1866378c6234f4ba4aa42ac18e92d29e73013402580471fe93c1e0148f4a8d0300dc01d80351e0d0ad615a8f3888631a0415e9357093a4d42212c42508624c3279ec15102ba44fa004d22f24823cf488792092452054c00442e1809a0b82341c68320ae054c83d4f959f2a06d40d891249f2b463c0dd90e4850b0a143444f938ade159cbe64f919e9205440ae91230e0e44fa7c7d825315210427c4c7a705d60f7c0d597891a7d3e1626e8008856b038c15a4f39856a039c06f8f389e0300dc01c80351e013d46015991a9a7f0edc3a64367b25e4ebc188c1f506ce0c42343cfe50d0e443a345d16b03764cf2343c1d1244d0af624f82bc8d031a1c34586811a7d3bbe777825704be49b275ecebd2095355639a8d549e9b0d241a6927c93470d241a691de8007000c4d14a2d8e7228b27a5c02d031d3ae6357954289d33ae427492089e9305440ae91369213066c0cb89089e273c4c94b4f43a3ee1c1c9204dfbacfe37ea74cce991d813bee0248efa9e7f3f2c0dc90ec9e1307047d14e99a77e4f2474c8f089e0701247814e718a024bca67dc0e319f5268e4d18e711f8207448714ec19d8241fa525c34721f111fe23f8cfa9213292c4844f19836206ec0de91b69e2f0d5c1c94dfb9bf604a22ddc1570b753c3eb4199ea88ff039c23f4deda20e41fc90891d71bda478a004c0091e1e003a789c70725e1003e01d87f9100a1374be0800f2a893c3e40296ae9d8341e438390849d33143474c87071d8111860028ed309ba00e432484a908c120ce0c48032841b095c18d9843102a20cc10696270c924a3a784d3bf1722441a781c04d0096447a77dc04b008e3ea2777d25704b24c1a75cc25704be476a0f9d77704ce07ccbf44eb380a6098c0424dfb9bf6444418e91309d5f14349df84ad093e554c91a4a4b94960c6418d91d49213242483d831720ed39d689f81b92035393e12b825f222e06e47f74285806e2e44142831b22763eb478c9807008e5222726c29d05d50a165c880371e263e9c88a84db008e0a143fa4dfb86320c6c8894b27a01e06ec7d64993808e3eea3a1c2a305d51cbe29b9a5a80bb0174397468d84b2094c9234689806e5d9a341c15902ae053c87e4351837206fc1a891328b4737ec7984519894a117a274c68d0d121a0c69f43d18136264c7b980891cc63e420f5c04f1c9903a6be180be81ab3c243818f0e8137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412a04dc009001a159c3d3856f0e9a06642b686fd03e6196c04d80b30dc61f1415340b380123adc04dc00d0ade15b432d80090c3e5ee431087a700321f241db80b31ea25f4c14b8d6f01350a5e74687030722258c8b981b920a107ce006856f0ace15b430f87a70e9a188419681f3052e2d321e8c4db09aa3cda176c09b08720bb204dc09b1e7a2644915921109ba1ed464543918e060af41bf809b1e7a3dcc91a896309e10ca6004819900190bb681081b922890a9e3a683b7259d02ce05997650d7102ce6f785670ade05bc3a68f9306520e42006c0b32cc60032148cda50681003600486170c420a44835800d0c3e02cc153807d0dfa0bb4bdc83d10f86066c76d87a7083e05d4ba28399021261e4787441f83362aba148c2a71cda0034a8985c90b96154415384d10c3e188405980092f722d347d987fb02ae0f443e187c5033602ec20f992f052235c46fd881910fa5ed4949441f801202cc30b97b90c42187c00683d103361f0ca8982ab08590a9e00680bd01650036310800901660254bdc819b001a643405f807d00025d64474400d801202cc30b841f03361f0c30f8621001a41ac15384298dfa418a153c7a7101a2d3415381092d0667ac20797eb144d0a9eba285fc801b00240598617083e066c31097b90f4e1724153800d2a9a64bc248844f0cde3d44084840f072623a2153c7a7001202cc30b841f0f8a10a40cd8d550b92172c14187c30c3e188404a97b9055610b40798e95052a0a9c75986c1000235940128da1121110b65a687fb08fe0b846aa85510f4e00045578f1707265d14b439879049610c482c99ea885302543b28bb92cd1107e00497b90c42187c20f86fd0d0e1a2c8318e4a883f172c30f8621001202ccbdc819b0d0e1a2c725800128763934179c703083d03f61a682170d0902ce00495310c3e002407e8621016606bc277861705e61f0c1d98f5131aa15ac00086bb2aca0f8a179c0fd09de5a4c3e4878705e605d4d36800107250bce00497b90c421a1c727842c824712e427740b381fa134400497b90dfa544c36e906b00fa185c310861f0d060dfcd0f81af2d2613bc279892909720b842e6814d02ea10a43e183b30d763c1c0c781090ca603fc1218aab05e60a0c23a8e4f1dea3abc05988051026048c7e8868d1d313abe79181b91ded3a668bf84a3087e4bca727c7031c9b10fc73a447588ea3abc91c84a324612aae7f283e288eb026c8e7917e88531bf43e4873108ea10a43848e4a88eb62b49b6436f837245aa142cd230276306a07ec0090dfa187c75e86171ea25f4c14280fd00fa547cc94906b0f8618840d797b90f4e11d408483e105e620341b7968302ea0e647648a1e88eb002475e86171ea25f4cbdc86fd0c3e0a1407e807d2a3e1884c94906b2e8a0bc41b7c37f1d320a5e3f187e1088230ac64e40fd8f8a185c7a88d650c4206bcbdc87a70b9617240008d5507c60a4c14b95311ea203f41b7824b1fdd0dbe17082b50aa255347d98b4d05760d3423a84310ff63e040ab960f001e4572142c621035e1bf430f80092f720a14835807d2a3e0dbc1f082f307a32d342208e4a86df002475e86171ea20a14c94807d2a3e41ac310861f2f725d145558686850b0024a988ebd0c4206bc00085c90b96002430b8f512fa6187cbdc82e106fe0f8c141855128a63d4437e83d11e8a11d4218868b06de392c0ab8e4d28760d442168b271c9e0a127a2c765069a62b410e80fd1fdd3cf69208703246d3af63108009035e0ecc1ef95311d791a2e38487050d153af60048eb7af72188437e861f0d0e3adc1758e4a885b10b421f92e09d6f1c243828ebc9c971a1c7258eb69a7f1f0c69f4ded8e061c2495548e9a52635bc21b88e8921324246b7c43f087224d2484c9091bda1c0c3f08f8f17312abe2fe8b4c92c7135426d87031ef91a1e343870312c52aae21f8351164d2a9e5578aa71ade2aaa77dc2571e893b262f099208e8762242a742d5880e0b522fec4392525002600486210c3e1d0cbe7816f0dfa17f4835807d0b9a12e427780bd2cc60bb476445fdaf9e05bc37e85510b9215b42779663017a02ec4b388711d923cfc7a48eb305da3bec125826b1e7a1f842fe4f498e06019279ecf3d0e063d22225c44b0a9d3e462b69a6c9f1f3dcc91a84fb247133eebe780028e873e3cb31861f0c42002437e80bd0e8641ac19194f88e8706a437e800119f61d0c7644f8f8c42069a34bc75b0d2d33eebe795932c1a2b9a4c6c98d2ac10b7e07182de95cf06a40d380bd07c513a63549a5288ff33ec23f4009801213a430f8621035206ac0b797cf15cd3e2614f995c95cf1734b3184b91e7e21c4781896792ce3e240d98ae69f133f340d88fb69ccf0944942422f845e43bc7e681d1236508be733822f1f6d399e0e581c522a508d673382349f031c0c38492b9257e421c80544e9801218840d497cf0356598c2b6861f10e23cfc7818967087213a2781c4d51d1b1f843f18c9c86cf05bca1d880d06cd399e38281c522d5284621c88e9886647a22b2c7c50d8113a68a29021038a46a2188c53714210a962b2900680131bf4834816f06220024b4485cc801341a409981a30c42159c2b783110dfa0024a2987831f123f9a004d06902de0c44099943b03461884be7856f0ada154430f82ab0f4e1bf4175829d054a5c541ef8a6911d2) (ReplayFast.packedGroup 6 0x3f4a898197034621c406a8a6b1f521ed4c1c40fd8012008c07e80b3816603be03886fd0012008cbe781f301de544c9ce9567092107ce038856d0dfa0024ab380230c4a13bc0c897cf273a07cc53486531d1a258c8289173038a472a0f9da570fe66152011c07102de008c0049a3300e205bc011800930a60644be782348047002403880232f9e598c105802301670674038402380e25f3c2b68009004613bc3128527019e082a011c6fd001201c401197cf016607cc10540b3801218b4011c07103221894be7856d0aa20024ab382ab1f660aec71f8023016610c4534808b08ea1374be088051016221c43e845b0bee110c2e9935c816701c40c886251c7e0aec7d980092f96067c2b781330ada559cb8a86550d521abc3e3873f0f0e0f04059847509ba2a9c52683d70b2e4ca2059c0b30e0a4a946158a89149907ce25d84948247048c9aa4187a59207cc7a740c99e6247448f791eb1c8647ea04dcc33078e2e62038c071030e026c37e998280e3026c0c380f3019205a400495670f4e1bf414b81452f5e00bc016802701fe0454a3797b3321a3a54a208f3905060a8c0388fc10c4a50ecac9878705e2418c12585511aaa5a1c1a6843114d20a2c106904b039a4d8a145ce8d05da135428b90cd1a024bc20c3c0c902d2026c0048187064618942759853136235541b397af02120a2a191c187001203240b487a7101a051408a95930f0e1f1cc6e84b92d0e173214bc37b2b250a2eac98e1915cd061e04d86fd030e12ec4ca4187801218b406495930f0e00241bd8e193192045c3e386b117c2026cb3195672f5e179c1f2836906ba16c437e81a11f6638fc0c387e30fc20a2ca788296830f38fc00487c70d621aa4ab387a72d0e548c534828b08fe10bc96340c98dfa032404d99830645032619180c900121bf40c3862c8647002404d80c92cc6082a064c09b0dfa032405e82eb073d032604d80f10dfa03241cf826b05e1032604d862502e6064c0d080092ace1bf41cf985b06724e74064906b0b9a0c8c25c8f8914d2194c83b842d08c230b43da8b9881931bf4004809b0c4a0e7cab381a10326616c19c85b10aa25f2c2e480c91e961f847d3439f813618940c98009046b586c11a42f3842e1972176c703260e49b48709291073e472a14eced505d9026e00487a701360a740b4959331921e1c08a87c705e6173425c84e885e71ac4b4384e8853b0bcc37e906305e64e7404d80092ace544c14e849194d20352179c09b053a00243168527034e547c105429d8dfa002404d8625065a1f1c3e696a70e7e1e1c14e841105d6550437082f2853b026c004956702e6189427784b90b9a544cb0d8a69054e4d8c8b581d32005082e105870501ab3b34921409b81361bf406a9062830f12ecc1140d58136035400480fd8dfa03be31685c93045026e06a809b2f5e069a06fc3b30821026e37e80df0976143406a80090b6214bc034807d01de00040d781a7013614fca9481871ff60634cf880fd07c5026eab3809b0415037e004862d01ab1bf406a90632c360a72011c0df00450a763128009053a06b4bd782a71fae10dc71e429d8c4a0024ab380d5057612447d987fb20d605cc2e684b909365c440ca8e3f020608d4b7d961d005a0dec1ae82431d223ce414590031cfe0734680855d269d0a2e38187092596073480540d5800205cc145943b0012559c2e480d5035a5ebc0f485510c4a16c4b8180c91fae1bf417582f104ce64941a68f4b28a229a47d387b526c103260b9943b085a1c0c74685170a2a196c125826701920a7232dc7e12f75165e1c98ded0e061c243da98af253d0a2e00480d50aa218940d697af2e060a2a14ec7e3172d0a2e15d87fb09220a9c7eb9003011238f414587051cc645aa06ac1730b2e03dc2e48eb30012559c37e8001287606546aa85510c4a0bac14e939d069a0aac79c80d500a25bec8208f4701fe15ac125843114d2196c8259363039a471232dce8d12c6145c9838d0121c10356ab38a690ca63a342308fe901aa136c77d4653a09645ac0e291c481ab3a3423084db0a2e145406a8b911e51107e20f87ca8bfb1e1c20845978012559c15586250ff6065471f81031f660aec6aa85512c36172411a80512c3a41047a3837b06ba1d942b5824b06da10c479c847f1a02124606f8ebe88ff39fc7818f12846b38fc1538235200511d695c870926a11186381936b20a2074c8b9442d8a223a3220fc7cd0e7e57aa1c8d31d09ae3db21b3c7a702d25f621a8cccf098634c216fc2df1efd0cb631296928653130400e42f381ee0bc417581952d19082e1058f8285db284494942a78e061c24965912f03a6402a14bc7e11f363e9c7cb97a904e621dc427959d198232ac2f78c6082471404824409b8fc20b5c7cd400da95258a2004c009001a065c04d800d02de0a5c2e6985302450a5e2b6891a83e74aa49268e43256d026e004800d032e0024bdc800d02de026cb88807d2a3e187c0c8810d026a04242e684b9033207cc32d829705d907ce04d8009001a1bf430f8191021a0664b529063155d026e00495310c2e003430f80092f72026c2cb862103e604cc2b6863d0c821ac4406971f294e5d0c2a88367052e118471341f3901a04ccbbb40b39f963a3204dc09b0f060aac3e187bf001a187c00497b90652188409986870ada0d9c14b82f306a2)) (q (ReplayFast.packedGroup 6 0x1e341bc4b17a776124a484d9130e2e18942a348b991722c5a42ac77518250d260f287d912110ab61a482ad22820d2c940483b907621527c4c6af29553e1ea6082489ccf097c73345ab8b5611b42b94f4d84be09649284349855a0d241a3911a85b73d3416d913a9f073a445ad4d75ad4e13cc6ba83c29e0b00dc01a8f049eff14f42d54c138ee2304a6d6c4af094e4c72230c4611b593cee79d81e49ee71cc439b85a897e72fcc7bf8ba69d8b2bbc1c48b0682473b1409146e39ee61b8c80d4b6796ce2ec2762c4f909fe41126d6cec51b5a055482b4e8189fe13e48004ad385a22b4a525ca4b21f90c5e7409089062e429a7c0d52f1a0516f625585bc9eff0e145b14f579eae109c21e92b29efb14fc2bb4f7ba65a161c8a54b6596ca0e145d64f79ae9e07927b9c6e3172d07d63c3837306ee07d498b4f6d82b641727abd2e708564a725f9c38107122fca798c38107122ff25cfc77f0dde3cc25bdcc5907d22d62444c77d11112da65d18b550d362da25b3cb9f16f61a6c5b34f4f84e21e94ca04f1785563c5a785c31b1e153d2e36b870e9e9316042c591469563291c5584f4585a22b3279eca7f16813ce6941843923c93cde31a86ef13b13c0e7818b67070a2ec275fc7791d7d3cc611983ef05ee0e04c524f17a8ae126271fcd23179a33545ab8d53183662bc71f4f138fc25f22787d5131d911f6e3ed8c98851f0b44137828e9e13149436c84f29e070e247814ebf8ef63afa781cbb107023012294c27104e62a021f6c77907da14a4ccc4efbae5a6662294c529128d3bde31993f29db71f6c62942f185e264ba76acd232086338a766c2ff067d3a6674c8ca09d933ea4c754ec384e60fa48424ebf8ede2ff275ec7df1a710b0616095c89d6f1f6462b4e998fb232723b1c7a505f21d8cb244e918fb22d5a6f6c7d919a9100e2018dec9cff1f543ef8cd69937326c6914e7d93da21da736d321263e16148a14e51847e2e3a71fc2f71c7d393e2268d649c9b16142c091629c9714dc3b986010906516c43288e112021e544964e3f8f0208cc1f7944911851a8e35185de9c63130c9fa88629c5b1d745474e23b1960df270bc4bf085914a629985289c1b0be43ab86a38f4a1a8a6fdc7950f2e4b8a1fdc3fb087a0b1a680c73b1a01247e3d4853f10b114a63b18528916f0e0417b83ef30ad1a562568695116e147a329c4030ca6247a6f6d999270e385a6e8c43d29a509fe13f830d03ed2ee635686b30e1d0e461c89328954f2a9c5dc92249b7b2fb48be81d521c536b62308ec5210136960848a6b34112bee1fa83eb07e22bea6cdcd9b0bd5360e9029083063647626a7c11b1d91340639a87490e8e38323fdc7fb2066455c0e291b48ff71fec7e781c71f7532261918c8897c32f847ea4cdf896e55a2648c1bf0396460a553cbb9154d322681a91b7038a456262ac575096e562a337c6d90cdd30b60aa815b02c2416a610c4af09564d82600c2ff06792ee65dc8f1921e6070c8754bed8392073c8804be1a2f2072c8ff4bb9836a06c48ac4b4d836606c47d74ae7841e07da1ced03522b206e491242cb873a0b2a3e6c7cd20aa6702179c6df05e50e761ce85550ab242d2557d0c726692aae0168134954f46140e3910c951b3acc1b940dd81ba035c77c48f5b48e2a6a047c08f011a23d2535c1092d952886600869b1a49284607a907a93b71d6c3ac875d174126c60dc9016932f065c2ba499198ae35245e689db15d11c9e3938d5e8a530be41e399c68a4714a429180849303451c0dc902292c709647164931ac0654f2493c0f5012d246e26195073475244e7f181d122191c4e38996049213079462a8207183123fe1818f7891d3001426e84d51b0521f637c97f8901b05d4a1d480ba2e265fc8e447fb8396074487847f3a1ce3f140dc91788f9b1f340dd81b920651f368ab81bf1f751efe25d87168eef0014254849d1d9d1c4e43a885b29751b8e1c2838916c11ae66af8c5b040e307a345c7570eaa2ea22b0c5350ac11a1e82781b323911a1617282e701091a0e72d843d0882530a33fcb2917da2e54a5a8cca8cfb1d6c2f883eb0cf919beb4987128cbb0fa41d3465b818e249a329d3871441180e17c8777080628849c383a68bef3f04c9d4367a47e0d9c8b881b9209d13c606e80d71de5110e221849d091102de2788a6b1c6206f4784401b816e006a2e9c74b130110be24f842e8b2f0f846e84517b072485a28ac7a319bd035612380d485e3098c17844f182f22a32275c7a33339126e1838e7c892b1824d0e449181ee5baa23fc77d31690936126966a88eb18246104425895a1092232c541126111860ab8ec288b712dc6a744318e961192217c0e109e110b61f7891288531b846de43d18d7e36b21cfd92d132e3eac0dd8fd286cf06f40e08fba868706dc0e08fce86470fd41a142ed8e626752144cf11051243da16dc349068e448216bd01706363faa15dc05500660bbc223857a852f08349af8f8d09ae4d4a011c67f00450a2ec5e828b0c0e180c65a428b997e1834687420b841623fa11acf5709b61374975420d841a3dec26a8f86841b136c26e934e84170f4472841f3843a0d3207ed86f083103be16b82db14f90356a82824906060cea059d0bb215e0c5c84640719c465f7a011cc9119110026004842900450026004956700e25f3c07780b32cc6) (q (ReplayFast.packedGroup 6 0x5e6898e3680171cec35887470c7a002c00b800f0c3e293c3e38a5502da09440228525093901160058017001e187c12880450d621cec3e3816d0d6e1d1c52785e5000a134c26e842300223622211c0170016003c35586b100d2015435b861f00de14bc38887470e76293c52a8d550f8e05b42f280530c761904b1281a31b8e28aa128c055009e1d1c39d8a4f00a237e46da8ecf290e3b8a022c7470e76293c02a805300a218f47708e571d962a2c7db400f80aa014400287410c7621ac68085fb001e149412889cf09da01142fa845914750116010801f0c7627fc501867b13f9003e2fd87411a0201540298051000a115439d86b1001e284c2118a9d008a31a446985552c722912022c777008a001401d8edd1bf2374c76745fb90d6015402980510c7a3b8472b8ecb15723eda00bc6b10d561c3c00b44d38c7618f44ee89d50cf6274a145c00508aa279402a877700a20114029803b0e8221ac68089cf1572094447484d5153a3b447638dd31be1094602a80510e82340443589cf09da014c31e89dd13aa17e42da9638802f002c002845513ca01440278631002e008c26a8b7d1c4d005e0278055000a11544f28ed71b6a13542fd89cc801f1d046808a308017002c358800f09a61cec30f87c702da1adc3a385e50d56005c3888d4304a2170455d425189a6003c00580170d62149439d861f1c3d005e35b86ab0c7a18fc1288b1704a21ac439d861f0f8e05b431e80170b820a2c24ec7d51e1d0a2e358873b0f8e05b435b87470bca2a4477140178d621cec3e3816d000a11543a387d70aba0a2c0b798530b5e506c00b428b8c7618f470d8dd684a31ac439d861f0f8e05b425d80050fb613744ca863b0c7a386c6c54011a8c21f44145400b8d62003c269873b0c3e1f1c0b6800500761aac31e86411c5628dc00586fd00223b2c026849d1dc21c446a1971f1d06395c128815d0f2e3512269c00f0c7a18fc26984b50925134e318800508aa279435886ab09a638bc71384d50e1e008e31e863b0046321c5858c8e89a718b40058631000a11544f2800f0d621d1c31d86ab0c7a18fc39a870f0f1e15442e099811bbe134c47484d503463b5c6518e9c89a71ac4355870f000a1154bb689e50b6218f43ed816d001231742698c7d191e378c63a478f8d621aac007870f0c62001422a89e51bbe104c76b84d50f1e1f6c0b686190011134e002863b0c7a13542698c87191e22cc58588872d423b3a318cee11da61ac431d86ab0c7a1c3c76487030d3d17e631d863d18cd134e26a851e882718ec31e8ec918d227042fa85f118f5004e77186b70e8e179476e87411a021cec2d28ecf0b02319466d85f319c5003e35886ab0c7a1904315862f1bbe004c44e85250a56104c30c800f2f9e54444c68199032e1c44d08971f2cc237a46bc400f882618bc6ef801300222e4c358863b0d561904269800f035206bc31887111ac6589451584391721003e3a08d010c5e004c29289fb1a821cec35887c90c5618640088b930e9218ec355863d0c820f143888a0d273a5ff4b8f94a7001e58d419f973d19e633846748ca918da17e4683400f800a00ec022898d286a003c0cd88151ace59fc6b444d39bbe2e4c0028ed91baa156c2698c95035206bccf5863101fe2ae4bcd44d39db20014765804d1c56002c6a086fd00761ac435587111dc25ff43ca89631c81104e0b6862f1bbe004c29287411a0233ba009c62b0c5e004428685ff0e823404002863b0c7a28fc0b6861900265f3c20984d314e215547508edd19471ed47644a718c7a31a46518a7089a71864be781992a222632009c63d17261d0468080051a8233f40058e4713f631a45388ecf1bae134cb4897a50026384c6c5819b19471ed475644d3800a18f426985f31946336c6728ce7063e33a2723c7411a02001476c8ee11baa156c6344a3f8c7a18ec3a08d01000a28dc3eb85551c363b7251bc63d0c76386c7704a3180a2015443589cf09da18ec50988d3138228da509c86b00aa014431d863d142628c451f8b0b09d9350e07d84bb1b4133f66a18cfd18d238ba71bc7950515387e3e38cef02d9386e3ea8ec88fb71f543ed4cef800a18ec3ea87d9193a352422c8d0698d318ec31e8c6919dd37a621984391c3533be31d863d19dd2ef622c8bbc89bf00143a4863b0c8258940ce89ef1c82137c6ea4d798e8234040028ea11bd235e41228ea49ba7155457049fb93f60012128c25104be094c72342519d16094472c4dc78faa10e4a308ea881d303cc0744c6b8e1e0baa3c7cc6b0f1e326255dc7d528c23a22506cd63157527ee2aa855d1ba5273e002863b139e27ec22c8a0c95132a24b2796529723011400284551d5a371c71b8de9059609645c84d41af025e1a67ec00508aa5682538cceb195633f45388ce29457001422a863b0c7a38ac70f8a2b29da1ed46a04fc7853e5baa7dbc667141d3ece4f8837296232c44a514fa98dae1b64b99871684af097c128825724913e9e17785768acb1ea49da43b98f560ee42b24e239c46071c0dd91789c4743f40da90e68fe71fcc7118fd5038a43f2711c1b303623eb21bbce2306ed39d673a92089f3747fc1a591e082f71c140bd496790e23cfc26a89669f2f3e543cc92da9f2b1e5c3ca92d4926b24d48fe4f93a1d206e47e34f8f8f2a1e649744f8da03a45040e291a49827) (ReplayFast.packedGroup 6 0x1d3248bc0970dae6172429c13f0f1a170c2d444ff89fe406497e84fb25f113fe27f901109f2404a27fc4ff1ce116162c2930288d726c489d442fa5fa3d7c80c842f25f1119e233827b07be20cca108917042e02f4235885331f604d4bcf84ef0a4a580a429d87703d20f7c13d89172b965082235c3df04f6245ca108267017a214c0f38f471b7211ac277485387be09ec48b942104ce02f4c7d81311b7213bc2b6862e88cf0f7c05e827b08ce597a419c30f030a5502233c3df07a2214c13d89172842099c05e804303ce13a40d58467106531d65b88bab01522f3a556c6d3155931be880843f226531b6296973698d321c41d998d08f931f246764c679a762f44685994f18b531966768bab07aa2a3a624c3c3032a5b8a61ac60b03b1276e36889db0f6d308e0798fc6982b09bc28a4c099f7a3c9c8b2842f22d12fb62ac85b8977b451478d9148974f18643154ba3827629c2397c7810e5d0c463028310972726149f64b9182fe14dc46ed59d098623744254b7d82fe18242618c348cbb477c7f881b922310fa64c2814a801b0fa4006865c90bb0f4cc3d885d19492d96aa0943927010b063be82c095a74fa460a49b5a9365c2cc0540fd81fa0efa40dc49518f11a66c4289c11aca1504a71449f8296045456944958fbe31da04fd573013e0342166c60909861bd406395ef04e610040bf8c5108ea21dc43c907d01c6213c45488250a760b3424a959703be093c24f815110350b0624186350f4a14dc26189232f7e595c45282c10d3110aeb4e89b48827104c5b28427085647a25b2c41323fe10f48f64b5f932a0e4a5a8c52f294526d61fc89b48b0b161c2c292f8962f18243058cd6949b0f9c5264aa781121292276cb1f17163234c3d8ab688472a9c2768422961f120c0054011802232e2585cc071a6e1a6c6234ae18212623a569c64b2de60cf2435c6db10d52aeec87979131ae0cea55cc3d516bd2ac63ef8ce88d2f0bdc1ea8696955b0f5c5f34a9d8da61b445564a9196062c3c5a14a8b984e318421a8b1c94ff0f74513470987960f545bf4547a7f212cc66194010a8d0b26063884f1152565c38482c8906706144194a718eea57d200ec17f0eb60be41e787b7003a24dc35295d694d718246564a6994fe2b4c79e409f813e1b02523ca471e1a2ac252ac6350dde20a2527c2732bba1cac4ec4a4d879624ea522cbef199a08cc5954a3f9cda3d247bd4a378a7a66aa518ca6903c921965de8ba88e3f184c62f44938a8a14ac3c696f10b52124c09f88648acb05fc38f4005800a15921dcc0050771032e00280ca94570014bea4a23800a369250fc005208d249e0028926942700145354a0d800a5f62149c0050525281600290048533001414c4669800a19a2501c0051cbd025e002809693ff001469e411d800a0472424c005109127f60028b508ecf00143b349fb800a4b3a4f2c0053079274e0029824939f00149d94569800a15a24e0c005144526f60029682932b0014be64337800a0cda4c6c0052e01261600296bc92c70014af34957800a26f249cc005143d23a6002962091a700149e94593800a164a435c00527711b0600286c08e9b00143a64865847a36c242ac2732a311f6e24184948faf1decadb961916551f2602f8c388f1f1d443ad8d088eef28143db4769895616fca46967e8e931abc35a870e8e8f354c2418d228e8323bcc06473b9f020792320d4610c811cd608995472de2051200bc72d002d1ade0df91328d633ba477381b11dd51aae8078ff306963ec2345c0050f4e34fa320cd270c0a34ea31fc7d91a6d18f67c78dfb268118ee7ca8f97265d18c61f88c088bf71f8c69b42dd85ba621a2fcc2eb310a24c22e9c3f1271114be1c281e48a371acc2668da70ce5108e55384231b7a3c6487544ed838636f226fcd5f3216342a252c4a509bd134e7988b64893b4f5c7c344319b3624e2211c1b717d9104e220907e860b1cf42e9428b8ede2152143c7510d15061e157818681930abc06442518f0e5c9a0b6c7811bf9008e3008984802f1df4694401389422b82007c3050861002e3008864800b001402a804f00161cec35886b70e8e18ec355863d02da003c31086250846179452782510e1e146c764802312ae17cc4f4400f800a003c145400580161cec35886ab000a188431287c70e1e28ca002c01702da377c00580050e8234040098287082615544fd8d85033e064426e8c9509a5104e0b6800b0e761ac42fc88e90c46387a143c7411a02002c0f3816d0e9218ec31e8641033a068420989fb31ca58944f7943b2f1a2e8c5d0867b174d004e3a08d01002e001476e85550026362c26e849c8027005c0028edd0aaa129c3a08d0102da002c0ce8dd7093a1da426a857f1dae0a1c311801289a7383c7508a4d079617c4611449d82da011663687df18dd005e211816d1bbe002c002873b0d621d046808ed9094e3b8424e86fd31ca134c6c380450322384404584df1da6188c76f87c7002d137e26b80e12fc651f428f44d38016068426f8ea4893b3b8476c87411a02002c0b6863b0c7a391c4e0819f1d4a325476483cb0f2a31220b6c00b000a115439d86b113ca189431185250f8e28fc0b6442380161cec35886ab0c4218943e3870f146e05b2022ced90e82340400580050e761adc3a38dd51c8e156c2fc84d71da6188ca1785e51dbe)))) (q (q (ReplayFast.packedGroup 6 0x1a4010801f004a013c028810907c202fc0d381330656153c3a687c300050d560298525003e06ac2938a1f342d01b6c4583af06aa29244fc8a1b00da11fa1aad88b09f6275424a8959139a0d544bb86d3182913ee36885f30af219ec27d897913ce3cdc470976889f718d42f986d10f461bb471884fb2e76269a33dc7a3009e01444f58a0f135625fc09d86f5018e363c71845798cf615e44b0826f12fd19ee4bc826f12b515e62f984fb04de2574725896889f717cc4bd8e4b130d0ebe5148a1d12be27a44e88a9d135225f43cf8e1686ab206c09d89a480db01b44c5405380a601aa036ca49046626ca035c57903ca1f7c52e405582764542029c9f506aa01ac4c5806d00a601541198a4931161dc202ac9b315c6015450d982b0ee101560368055009e01be24180c72059014e02a8053009e13ea036c3f5131501ae1aa88cb2ab619ec38b949d0f0e1cfcc15806b2be201a403682e880d7622c0358069009e0144036806f1fde26e43fd8bad0be618d44ee881b134a0ebc4db467b8c2e50721aac055009e01444fa867b12061be4b6f871d0c2e61d41aa8865139e18b40918787032a064c3da87df142e27744d7813b17791c76aad871713725b7c38e87df130d1c7600f8025099e1be43d3806900da0ba436d886b0d8209b437a988b07ca10444ba8787285e17fc4dd93a30f661ec438e49bb8e5210d24dcc7df144915962f9856492eb2d544db8975137226ec24185f31989240e33d88cb8faa29b233dc9f50cf61dc653387d914e919eec4586f914ce29243b8867b0e1e1b5c51d4771b1162924b6f8a1b0906299c3b8806b00da24b448188cb176216c45dd8a290c2e61d4432862d0e7e1e1c0c68191032a0e6419e85109777180429b858c9763622c5d8862693eb27e43ef89f49763185c6b54ae395c629225d6ca1d0be627525cbc0c7080e1aaa27dcff3250e13ec9444b87821226545204b6da5be13ec807487990f24af2571c05500a62a4e37b985e94170634be549c5aa7256142ba85a50eca11b24cec6270c56064462a412382462b8a4c7c1ab345a06ba4c1c7d52af9228e30988a290f3402427d92c48f970e141c0834e8e271f7c55047098fbe2b3a2f2cf451671149e07a80be8a231c2429388650c2e559cc49981709320bcc64d871300122f2c6a886350efa14443e387cb0d660f94a2885e516a6340c29887628a23605c00487870726305c1f385108e271c4c31548658c2e53fa389c7bb032a28fa384c527302e185c1aa82f30f5261d4a0e87310e7e1cf43b6878707ca179c5af948302f20ea443a94810a222ebc50d8d2317fe52b4389822d03f207dc6ee451182f20bcca4183a910ea5204c5795673126605c24c8511173257fc5f8451182f20bcca4183a910ea52042888483178a57fc60845278c2e559cc49981709321ea45c18c3316aa30fc241831f18a661d4a0e8c570e621cf41c48b5f0a23183c97c431f8fc6315a179c709063e0f1c4e28baf131e21e428880090a4e2e2430b9893133a3774544809b0c1e54a431586272ace07a44c18bc509325564179848310ca4d224e2d817131d21e63d7898e8a4f1c2418f899d15120f14a38852710f126761e3899c8de71bccab14511878e2f2a18fc709138a2a241e2898f0f5e149c6198c27097e314c2888617302e559c61f8b550c1e0c7c62b498f8e1221e620b898e8e1321e41ea87af0fc21c22293c52704f23772373c6e7097e14442834527817a667c293941f2b965c124c7cb6d17322db457b899d1702282ca4280c7152618544c78baf0e1266649f08ec296db0f1c5054a939b6e00a45b64a0b9706316c4e28a0b1b6e00a458a8b6d0135282e1e383d51866185c4e58edb131f0f144c796632a62586c0d5498f931e2a4c4e5ca0b13952a4e1ea83c71d6d263e1918615131e2a4c5c0ca0b17a12db606889e095271f545494af599f606a2549c613097e2e0c5d78af733321de4063894b206622ac6d184d934a1266626d8ef2931f2a2443c9471171121e63ea8a0a8f5f185cc3a87598bfa50723a7c64b03591c263848bca858309cc160434f979a50ac1a78bb10c2e605cc499567175a12645cb8bc30c1e120c3f081e530ea1cf43c385e716da5064b87434f869e2eb405887e1179e5b7c0f2434f869e2e040bf93f707961d6443c87ef0e9d1cbe0bf853705f60ff439787af131d1d661a78b8132922bd23a7d4372df90d3e5e68ccd13321e7c1a78bb11b7e185c0c68a930bd23864ab386d3097a2db45e1842d15e90d3e1a7987915ea2db43a78bad0f0204ec5cb80c7004611f4241954d17851d3eb6f88ea869f0f141ef87e103ca1be449096df175a18145b68a930da61e7c57a826f19ca2e1c26097690e3210b4470874f0eb22f0c422834f1775339657a8b6d175a04ec54998cf172e4e74c8789f3018e05246c74cdb929a20940ee4ccd81622f3a627c5cb189d32e62d38f730a7a68f4aa44ca9839e07248a04ca5a32e07248984b93a3da3ffc0d9918e8b5714f42d5459f9726167cac94ca3832a104a350c6a12df90ca63688328992b044cabc4c778216051cc2c8c76991b0cccb854669809654d21b4c16f2f325ebcaa383690cd1321e0b797cf0c96042c9ee93cf0b2a284a63dc5670e9931e6195874c98ef165419b4c558a7a31524d8d675300d1cce325810b2f9e0d941ac87330b2a) (q (ReplayFast.packedGroup 6 0x20ac29c853b0baa174468584c105f20f3c23883ad127e09dc0f7c89f0fd2138c273880501c202aa092ca090982236c3918d0b0be611c42ee893f0302060c44f84e309ce12b407081252ef104f60828a0903da030416c8015003a130446d864903f6191c01c82f905061d8432186330f4614dc685882b0be611c42c485dd127e11140c08183113e1fa427184e7100a0384bbc4125900a21fc3f4844509f21994245410583da030400a801d11b666da00ecc710c8e081200ac01d04e62c7c0f788db003a09d413b86a50d3a07b417c82d9050603043b08643024a28245038d0b0be60f3c238893f127a23dc42d864f064a0c8422b8159002a041408185dc802b0054bbf41258c661e8c29a84590bde2964b048a632b4a20ac4fe88f90b061e4445088c109c613ac070813d0b7900760f68643003a14d40228125126e13b2092c01d0a6a011436684c1140e282429d853903da0be406087610c661e8c9cc89111a1617cc1e78c730f6e0eb449e818310b62ed4192825f02b2049440788370fca1ff43318347058608e200ec1ed05f21d8431987a303de007441541ef83da190c478893703de5824276cd0b08e317cc1e789da83df31c465082f9079e532200ec1ed003a236c3b680c10c661e8c26086cd122219840f799b71a1507be36687a30c66130448886e503da236c17c87610c8617cc1e789db0bba11c449f893d0302060c47b885b2c12193c1928321141233fc22b8159024a19cc407822d03de1f9200ec5cf18e232843658c8300390b6616c84ec8a3b236c27ed96d18c513b66508ab703da31c432185f12b4e24fc42284ec85b307b416c8acb1a1617ccad3893f108a61ec59a42d9818207b416c896d12e22bb419ac5ef08b21b34260876107aa1edc194893f127a23dc44f88bd2c12139cc1784eb0402022c25680e129150b660f68bc7102e07f647d884730f62d6a060c0c130e607f2102cca10be200720ffc605298d030606081fd0dfa4dc20fec1ed0ec207fc02286cd1a1617cc0fe83d50f6e24fc47b864d03f201142f983d50f6e24dc6828205159508ae1ef987e840b1b6c02285f30b9e1f2413d83df30fe0adc9ce8b3516ca0fd40bc8193151e661c0e0902483ff0304abe8ca083fb4fecad340c183da17bc29a87610fda215c26080c10a1a16c42ff862683db190c5c589a1133e2eac26085ef177e14d410285ff03da07f49f188570182038447888f90b6212ac28688db1182638455484eb0116656440a88b5100e50d4055824b050607fc11582d931e6147216cc28304961bf416c86291d0a493a0f6cb8b17362eac0f688e131c222fc5548643177e13accac881911b2116429a85ef0abe12bc43197f483db2eac36685ef08b2130447b889f2c12138cb00825901c212b427e808d066a20c40f644fd97561164366889f2c0213042f784e301c223dcb0482050c862efc4cf89a10c66276437f84fd0a3a52544588bd1100613ac45d88bd11b624f4c6087b7051a5de2275c5350bde1164554815b0abd08163668bab0bde1164260899f1342242c3f6943d2b4a238446f8259095e227c45e84e32c022aa4070815b0fea019c417890d03da1bfca4a84eb2a161a4a0f6c1ed066a0812524c23b03ed2906ac9864b2a711d4e3aa87570ea62e8251dd9eb137a06a2514c6d1115d2896be795930296052468a85770aea00bc0409588943b2c4c3ef8b14943708ec5734a178a6618d43be8e54941f09e4c7f467b8056009c05a867a93fb1d7ca8a855e93f30d6c52049f5976e0d3a4f5d91d035504f609e88d093d312544ee4963a78627c415b41f1860e258c1bc81f10851279e1c6821b148127763c68a1293ab10cc21c920293a3234c09a49cf8dee14ac38749cd82fe0be41e797192df926fe25f80c70dea09cc3d282d10daa57cc1cac00d10961cac1ca49bb8df221aa4dccab119d5165e2cb801e936f232c38b49b382d225f2233c4690065007e00f84668927007c24949af803e350a4d5c01f1f4d26a600f8d748863007c21849a7803e6842342c01f0d0901c600f8070934b007cc5b49a3803e3d0a148c01f0521262e00f8f469313007c7124987803e26fa4bfc01f1311010e00f804292fb007c67b497b803e37724bcc01f13f925de00f8dda8b2f007c2cb4975803e373a4b4c01f1b99258600f8dca898b007c2624933803e24ca4afc01f1b85257600f8dc092b7007c6df4959803e36e248ec01f1b6d240e00f8db29197007c6d843d1803e0f423d9c01f1b551dc600f8da08eb3007cbd6471d803e367233dc01f1b3115e600f8d968a47007c6ca44fb803e364a267c01f1b21125600f8d8c801f007c0074429803e35fa1d7c01f1af50d5600f891c8657007c6b942ef803e0bba0dec01f278d00ce00f8032810b007c042406d80da268c7cd406d94964402035c3dd00d61be4c67406b803e1be418095ed0852007c36c990f31ae0cec13385230e1d01a60de8fd880a71be4360404f8bde0d9a010c527034d007e00f87b900410096c578bf30be23c0a010c8cb0ee1007e536806b009e007c30b9875031a1d6200fc04f2dbe1be402985250042007c01284cf031e21ac490806c809f5b7c37c80530a4a007c012804f12422194267886b00d9013e02780518eb250ba027d6df0df2014c29287a7003e0094311861729ce0d5402783e30db60a4c388404f8f4e) (ReplayFast.packedGroup 6 0x15c25582631d660214724824b04ce012c7558e3502ba00e448688ed00ce11dc06d8d772ec6367a131c4ab02ca016431b863509623aac74b815d120a223c3e7423780b2059cc6b41538c96371202cc1531c92042c02c403d896e03ec01e405980b23a7c11b8239895e3aaa11bc3450c7218d40a98e49046e18cc41f890d00b23a7c75587950d2108262538060840b18e4319831b041108060ae8eaa83fb129c22f85551d45057631a86330f36097c257869080c318dc319855b08bd016602c815d1c920d84030415d821601660fe815d00b25ebc0d441fd82ba0d1431c863502a6392411b883f1132016431b857f0b3616747538e97090a123474d85011b3e598cc2581a482bb0d1431c863502a6392411b883f113218dc0ae857f0b3616747538e97090a0b0a0aec3450c7218d40a98e49046e20e402580591b8a00dc31b87bb1c0a040c3f3808701225ae46cf415386c20db473784271d1d053613183ae809b167474b804d00ae047425197f6823b18dc31a857f0b3a3a5c25184888217094c755405b8c6e18cc28c82c280b3016c02c80619cde097c755405b82160d146b086390c6a18cc02d93dd0aa215b474980611c9208dc41c8885099213dc74b406186d60dc408e405b9ac204cc64340599ac21cca02bcd610c7218d403080571c3a055c0af815d02a2371474f8e6f1bce01641a2835906c20d9408e8e49105a08e202cc0571c3a05446f381571b8a042c0ae8e6f02be3a7c031814d1ac218dc31a86331d8231dcb89857f0aa215b474b97ab1d25015e1028057192a379c0a781911b89015e10280571cde05640a98dc50c96379a02bce0500b637140a78de702b63a7c1028d6100ae04242cf40579c0a016c6e2814f1bce056c74f810300b2015c03086390c6e0b646bb80f10516241441b87e50122367c0fe82011c910a2e1028eab00c6018431a863305150b661028e0500b637140ad8e9f1d56040c02c805700c6018431c86370c6a18cc04587e7120e0a2e347828b072d016e102805b00b2015c31c8637033a3a8c6bb808b0c96379c0aa81071d3e1f9440080ad09b60b0e3128e9a851709acd3b42398c7218cc11c420580b6018431c8635068a081474f815b02aa05846e28de71cde0644085835906c20d947028e49046e20e4401828a84730c4c1998238851735840ce8ea31aee022c05697c109a2136c7498e9b0ad2337c19b4205868a016402b80610c7218dc31a82051bce053c6e282c31c9208dc41c819105150b0e1028de702a639bc0a78dc506b63a3c0c881c71c090a2e70281070fce022c13bc19d1aed09d60c88e048473082471a4205868a016402b80610c7218dc31a82391b3e081407f8113021638146e2809102b21f9c737883906c208dc7244205868a018c030814d1ac218e431b86352df613dc9e7857f0b2a3a5c5098489112e20f411b82048473018c030814d1ac218dc31a80eb05725bec27b93cf0afe165474b8a130912225c41e8201040b39241b0836b1cde04740ac8dc4840318e431a8237068a033401393ec83fb0d84b5d8a5283f74c4c8a081d3203907be97381d3201d07b60f681cd03923ec20f6cfc903a643aa0c1cbe1036a06fc7e2418182623f0209ec9c11426105200bc2d50276183c2418016824b17bc569945c820b1004261860902fe4e8c394871b0e421cac2db401d8c2a5bb4c49899c802b0054519801d0a4a030636c98da803b00740608455020a17c45e88aed03fa4e0a082c10517a21f7c5e741058c66041466c8aed16b61b3c4f941058d962f041ea88af1585030600a9877146502ae4e58b80811b006c4f5401d9a16007461c86cb0c662cd49d18cac803b00745658d0b0d9618cc65689f31669007600f8015803a011400a8c3903da0b6404683070ec229ac2e78d0b30ca3192046c01d008a005461c82d9018207b45fb82f71a1617cc36684c10ec20f541c0920b127e24f444f885b06425c8c0fc84e726e2029c13d86db293d007616c81ed0a6a007426085ef020a09ec1ef80ab32da1164470808d113e638c4cd86db1ab902ae0f68761003a17bc29a845901820b6408280ab0abe1e5466b40ab87be09ec2f784590d9a130429a82830ec218cc3d188bf117623dc44f98e311b65824b0084e30d521b6cc7081f90402029c04580e102f20abc05595412d6e201417a873f060e224c41593d70ce60a2c09286790efe3062092c6cd098217bc22c84e3095a355c67c8692820b0b6400e8015050603040f689c713920cd462d408d88b21d8432188e111be1fbc47b88bd128258242b1831d13b5007606081ed011a0074322808d0ec2328408287ef12823822082c4fd011b17c4650401d818207b400e851d117500763b08ca10d960074327851d11e1007665086cb0a6a1d842b1855f0c660c7418a87b7127a33743c88c9e802b03040f687610b9e0054323801d126e02346388ca119060f3c3db408d803a24dc45d889b0182005432481ed0402191c01c82f905b20a0c3b08643098211c468585350bde580455484eb0abe138c070831d095e29cc3fa88032ef202ac0469860803b030400a864903da07ec323803905b20a0c32188db003a13040828a09024a342c2f983cf08e238b4a81893f0302060c29c81ee824b041450481ed01820b6400a801d273219240fd864700720be414187610c8618cc3d1813d024a))) (q (ReplayFast.packedGroup 6 0x1b6c545890b287a23843f781eb187e16d462b41eb898207ac139848114aa333a0f5d867150906de6258b49086a33220d2c6f91e9505964f8896301e60ac20aec109132a30020a9c54b08a5053640d85ef19c5051e36884c10ac9050e1e489be81df03bc2f2411d826e161208ac7d50c7d038e3b280e2806b1abc01a41138ebe13aa085c3e10cf5041e13c8a1a81ff14f442940f98ea633ca07ac30b005a044c1bb40eb8f4638c200acd4d002a34ea073cd3518a611d466940e388de67ca057cc95015d034e5d2869b16fd013616d804c815f0ef41879578814b14f41824093862e38a2044cf711de6074c78e406780ce452c8d681c72625019e65491a503aa43a2030c1d503ae3eba02dc1430292152408a89fe80b3170465c405782de3e42026d28d05b6455c1a592e4807b12dcb99983b08e500e663f85f1193900d635a829b012d00be29e89c4800f00bc0038de700c238743118ea703a60724026402f807200d40178e1d2a42110472e4039805e3874003805b1bcd00d60178e1d000e024c6f3402f805e3a7c01a8e050c42001c6f381c91d4d00d601a80071bce3a9c0e997031b3d00d601786211d3d00be0038de7007a38740178101020e09d46e2402f807a387401a8e9b0956001c6f380490c7218dc01c802f1b8a015c70280591b3e053446787e50112019a02cce9b007a387401c80572e06381202bc02f1b8a12acbce8ea2805f00d402b802f119e01642de4035806e00d413b8dc480cf064c6bb40598f2a3aaa01ece9b095600f46e2803700ae016446c8039028d00f674d84ab000e379c0d881b91c0a367ca908ea31cba065c6bb803509b622e402c403980723a4c0038de70afe161caa98e96807300e474f86330c6e00f40fe403980723a6c069803900c23a6a01cc6370c6600f40338dc500721462049c1b11c09019e01e803b0c6e18cc75584a908ba02bc70e80931cde02940038de70092015c31a8633135e397412e80e300ce2434382868e812702bc70e86370c6600f475584a908ba05bc0038de70c6a097c21d8e5d01263a6c25d80fb12fa3acc1338e491c6a1e5c1268691121a20fa057c6330c6e00f475584a908ba067405740d38c4a3872057cea309ba35da052ce9b012713547514061800e379c0d881b9009b3814c258d9e807b013401e405b8372367a01ec03d1c3a223401d8059800e379c0248057036206e47028d9f2a423974071806704ba3aaa01ec883007600f402c8e9f0ab600bc6e24059809a221c402888d110600ec0038de70092015c31c86370c4a3a6c02c80d301ee03ac07880671cba367c6bb810b04b6095405780891c9239bc71a82830fca32340808dc480b3189474d8173009a220c447803b000e379c02c8e972fa218847534059911a222c0038de70092015c31a8633096a1394125806701ce3974759877104ce3aac7248e6f014a38d2026c4a91d5500f64468819000e379c01e967f1b8900f6441803b005f001c6f380490c7218dc0ce81911aee381404581070fc9001e02c815300b200bc64a8e050206001c74980570c6a58742bf803d1122110c74b859d1d3e156cb4b8208807b00bc0038e93110a082474f805b00731574751402f9c3a01640178e9f2f32186c70281b71d4d00be02c864b1b8a001c7498057094e156c0308885111a234440c85b92ce615fc08e4007805e3a6c0038e5d0c6a18cc01c88ef1d56097425687070d1d00e675588d500b200e4b0e857f0c96371401b80071cba00bc74d80e700ae09740268e9f0f2a16f201cc0071cba110470e402f80b2358401c8e9f007a387464a93ed0b3e192c017856b08b606b201ec0391d3e01646b081e12f324fb42cf864b005e15ac22d81a4807312dc0038e5d007a387401c809302ce10ec737409380b2192c04293ff01ea069201cc24b00fe01ec01e8e1d096e001c72e80590c7218dc9ff81430c96381401380ff1b8a00e401b8e6f1ae23aac72484af009603343f58d9f01221f9201ec4b7000e397402c80570c7218dc0b28daf192a03e41258e052af2192c01380ff1b8a00dc01c8e6f1ae23aac72484af009603346cf80d901224dfa01cceab1b8a38140ae8907102258dc7514007800e00f4737805900723b046e280931d3e26cc20e824b04ce38141028e34823b50647024093800e00f4737805900723b046e28ea30ab2015c3cc95531d2e128404985be8073001c01e8e6f096e047401c8e9e823b03ec0b489b31d66092c1338eab1c92047471a403d84d600f201cc007096e00e46e2857f012608e40a6c057028f2fb4751409391ae23b410040398afe03ec02b8163134e02147598e6f1d56092c1338e491c6a047474f879b095e1d040ae4007846e39bc0a68039012615fc70e8e9b1d3e12ac07280590c963a7c02b8dc51d4600dc2ac8bed2f36234446a8007102250d41c381288127053470e80931b3e051c08981b31c09051e02c814a8127051c6bb80932881051e02c8ec1029a052c05397f28073053470e82371cde3a6c25c8eab02d2039402c80570c7218dc12f84ad007238d4133808503d603cc6cf8d77008e00d4b568089009a1f9407f81468073097c02c8039009a10747608e051b8a08161c58204829b08dc737805904c63a7c25c83af029a3aac73382671c9238d4ac9811d807218d4319811d009a029444b426381ee059411b8e6f1d36) (q (ReplayFast.packedGroup 6 0xd1a19ec437087203220c3c187086e634219dc1f1021201ac3d583010e9a1be4a17949d29c6188c1dc805310d60a041b841f1adbe07c2108c301021221ac214821513be621a0f8c33b060203ec1e081f10f5627741b488cb04220cf21b4c7ab13ba0c041e093d113f207dc19ec18909290cee07d841927a103ee07d935a84cb06445218269067903ee18080fb06d6686a0f8c1f104f601e419d990126b507c603c8081060204243d593d107820da4132841906961e344fc8a2703e227c40cb898d33de5f6c9e2426586d209949e8436986020f049e898fd02c6289a132c07901020c041328418867704bc51342618602098419e834102ea09a4465426182de232c180816f070e4d6c0b784bb04c25b7c1c5426186020f043d593d106d2098403d816f097610641c582658696304a130c26504c20cea1c5c1330b990e1e1b5897c86e3149c0d5436b84d628021b2c33d068209a4bf5435981f65baa1a5c38d071e0212024c049006e53da1a3c4a71f090cd634297f8864314f4ac288e90c950c762e086152dda624c02c802f0322192c2498628862b063419542db85b61e643ca8f6085b73d6c3cb8f8a85770aec3ea87df05a737dc5ac42bb854e1f645ab80c719a90a9e5ad80c719b1045608a81ed9d7a34ea0e7c1ed03aa075c0e78fa28533075c0ea8fba843b3f3c0e990f082b305840ac90da82e34d0c0e99032829b497c92b831d25ad03c6078984104560cd413d83c10e7e0ce2078c33504f60f0439f814d0c4a1c5c07886b3067103c60a6862505320b6c07883352d6e09ec1e0830f016a033438b9885060e1cfc0b8886703ce00cc3a594cb2a0a1d6433a821d14660024a51852f05a50a9678184ff197e1f7c660414d85b60cd4c42827b078224cc183819d284205c4187829910ce55e4a1186272cc60a94012814d137242a467884b713150536c7682a7029a10dc51f42a78be217cc02242a5854e10f415242a7a60a0ed48cf4299866a621413d83c1060e0a640b8c17112c90a66a1082db01e209ec19a83c1060e0c843d596b7061e02d4019844d053210249e696630e7262140ce82bb088e55e4bf497150c4e41ac24783151d920a9c34f43398f8e28ca19ac19305b50cce37186091e050c8619082da864b064c1e043218326587a18bc31726610c7e08089b0863317d42f989b8862f437c18c9304861763342b78c7a85b709ec16d99ef14650b6e13d99ef2dde66d416d873f0f0a1e0c1e0941906160c5c6f79580862f5c0c0c88a27062e189400481e529460aac1c282d389fe0b4c33f4317862a3b2418b83d513ea3de218bc63b14610c5618a93332052074c8a64315886e10cc94f42a78fc61f8415394f11c790c2ecda829d1bde5fac31542db9fea1f1a16cc7cb157262ba169cd591d910b0e64a864b035d0ade65292d885670ce41a082ff2fd50a8687f8f112206443c72190f680a71e9c029429b93063a620f7c1ef22650a2e0c6861d293a0ee4a71868a84ef01244c941c79ede071c7964275a382071c99d42638db60ada12ec6330c6a321212dd30f0ab242ca11cc24d0aaa08e212ac7a10ef6217c205424da29e40ac0dc921a847369748aa4237b25211cc25b862684631a14d0b4205b08e28ca100c3dd060239cc4a997eb2b0218a20fec78d099d07ae3ef834e836f1b1c08241a5873650ec13482b081371e1c30c86170f4e17fc0fe84c10402081437c949d07ca026c59e8a1d03fe05fc472944b2c0a55d457b8a8534820bfc4f386db18da28bc4658f4b010a21f44e7823903d5060613983952c51026e04d8787040a52741f286f90bfe186410081fd0982031c11b8c3f0a6e315c1188b83071206040db939d2da6643c1f18a89287640320c0c5ff0c3208040fe84c1040a1e1ca4e83e5013608dc0d28c3f0a6e031c37a86f90a1a14ac3119597114a22b4a0587f10bbe29440bc8aa30db61c440c08684846317fc30b861903fa0804102809b09821e1ca4e83e5046e069461f8537018e1bd437c87a702120bfc0998231036e14343119597147622b41f087f114a22a8a118c1330c3230fc29b86170f4e17fc16782391bb20f8455182e904de03cc0f4823111b906debfc871515461b0c36b89f30c6606da0d2cc57187e30dc69795510a1a06946254239821204ccac18a3b0682347c1508c2313f606b211bc6f9068a08dc50c82cd086a0f1c2988939175d08de08286c304e605fc29b81ff33f6237204dc787040a52741f286f90bfe186410081fd196e2cb4619853704e639ec1e2809b079228bc56086db13ce0826465870e840b17fc30c820103fa1304102820919a62cb461986c90dd207fc47088e52896293a104c61903fa17fc1008205098208245a98a1d03fe238445482b308fa5534ae242098c3207f42ff8201040a14dc104843518a508263648105063d08166908cb7167a30fc3648104840307f4260878730f2583449095ed081e0c1c1ef81790afa1bec116820111c25bf464d4201909e22a410482051a42080459e420999a62cb456083f505a5081648088a9118635445a78201818e1b9a0fecc6110362c74063853707ea2a2cc3c960d1242103c1ef953105d653cc7ff41eba9ba07ac6408d1119822d146238d311a5612fc06384830dea09cc285944f168d07ae0f58cab008a30dc5998cf50d9a04120f5d4d50df214d40db870f0d86) (ReplayFast.packedGroup 6 0xb42588613092641bc2e385c506161dac51984a908aa4c6c85e855d2661124e30a8059312615143c696e90b4a189c24984b32a3912c63ea8dec89530f8c0cd82170d0a3f92253c1892a81128e4c298c8894304ec60f448fb20e57ca246ca211881122e1e482712885122637b8230890b331c6a4448187f22dea23bd7df2f961ab4bf74475864216aa19dc33b21fa3f540e891fe88e301f43174461841610fc11a42ed899a1afc39c80590b8e232c11e987105da0504524803288bf4814220929a88bb3c2c7a04235846a3d7497743adadda185408c83ac88b701e4bac9898851757e41454455b1421152045c08b0949115e3ef8b1688ab341c3ec8d0a88a7228c660860b19b1113643c8e81135911163ef84439a6a314c6818b531c2a334a21ac4970a561c5a214c77d161d109e487887b2df90d264dc8a4106911076424805888170bdc3ab87a30eea04ec29b8a7110c2502c3508922848305240a5807f005a09043394409880201ba1dcc40105850ed63ab82f906210d2678b915082331d2c184811912bd07763f081dc859323242c842c58c0a1e043cf872f0f5a0e5a161c2c310ee23845be42c384e60b220eec7e303b90ac617d83f10a6e18140bf9a4f1042174a0eeccd50dfa28cc0ee860f0c12348c2fd828580b22124a19851083bb2d5c06383f50dfa53c451981dd1a464df437d8d53050a22b43f88ec3058a315c119943318350a1637e8a3326fa1bec6a980c70dce3a34b7482b12b2e1c0c3808e03020a306ca198c5683bb2d5c06383f50dfa53c451987a70afe0b0c004828518360d241da884d10a252049fe88252bfe325c0ef81dd069e354c0bc81e1087e0424a2987830c5e0fa420895110fe617e472943b5818e17b4162847d0e8e08b43c195c68693031c1fa88a7115a520441387f12bfe077caf98ec3069e05e4574988518ad0b0e5ab83f50dd21bf4a78857f14661e1c66a80c7058621dc47083490df61d1c6a9877d076a229c45693fd0fe219b4761822d18ae583420783070af90ed606386e90a1217b4381884d27fa24b21a4c6fd146633543c395ed2daa315c5be82b08587031c42788a90bda0b1423e8e330e8d0a163f182848033572c00c42b18dfa3c4c2fd429185861d3a107c2ef12c204b43b2803308d21952044c7d91ab9016614883b90c2a5ba43d4995b27de2474cd696ed31261ab435f86b329be0ebc02c83b5046e17142e38625075e10541b38349119610ac126839d041e022426e8a970fb21c7a107c92703361a1410782b085230a4430a83af27a90a46148981732b61052148c29107f21854b7b83eb07e2656c5ef43fd983a1f5460d4291912a18549f796ed3126028cb81819105220ff40ca86150d7e268c0fd84092c560eec17944098b8a262a1fed6ed0c2a0644b81995b123a065447f82f303f50a46ac0839304d2065414843b98dfa4fbc35999c914650ed630a98930a8a68942d38cc30c4d0ebe64a97990c550eb63c68766872f0bec1fe8537273607fc29b99fe872b0f844f392ed0dc202f44ac8a0f13490e3ec918af4871b2ca45a5838b8986120c3008e012df90e1e1c48bb286e30f740c8832683072f840c191990366403a08ec11d260644f42c09134868f388c8cc98f923fd0cf60df81b51f850cee59381b90d6d0cde03c93fe839b0bac1c98fb529e61f7c79d41c9839207347dd432786022512077c2eb1f6a29a40778605234240640e2913c8637405c98281d322750b6628b839306ce42b478198af0be60b62017c64b005e2892145d7cf034d09960848c7884c30424193874c848b51dc3884225821a0cda10fc0c7185d084680c8fa106363fb20f8cc0d0fbe302a0f1c3c303360eea08dc21f01c60212024c14f0091030607d871703e20624180811b0f56042407d862d0b26078c0f8810d018200c4108856709f6153a108c1e302360c043d5810901f618b42c981f106d608449e8868b12061872060c30106d608449e887ab0212164c08680330182132c214868b0c39030618080fb06d608449e887ab0212164c02b816f33e6089404284e50182532c2e481530e7a1874ce8828b0db6061a112c36b05ce01f455d82250ace2e1a108c3010f5604242c99a1b026601f20f8c30106d60f04d0d80f30355078e1808341184606ba08dc62f01f703ec06481f104c218ac30e84fb166103ee180852b13160dac132935b0781032608d80c904c218ac3e180fb27a1046e0648787060225140c880fb07810326180806b04c204243d5874d0236032429185790a823594029898d1f52078c0c8857483c71eac08483010e9a03242bc986b00d6148c37c821103c60b3c14e98ef026636020f1c1f10f560424180874d01921504bf683010f5604243a680c90a4615e4c2581f130d6127c170826100d61be410881e314221544189833b068209141ac833d05be1184344433d867a10e48f884a123e90cf695184a1254d0cee09980c8848b0d041ac9097087241e20f1c24b15c20d6414e969931de06f46c040c98f560424180874d0192046e27d942e819301ac3d5810906021d3466f81f106761abc36d86d70e1a0f04c35811b0a9e00c40c3826501920a720c3c22515c103260f8849f00d62844180984b04c2092c1348265030e0cf4064921308824a9a064c33d019211041508f35048a4832064c2df0192168c95081e30aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2222bc4350ae20aac1dd862e888b306c6a98b57002e33521cbc7df024204ec1f88c6f22660dc43e54121960e303c6028bef096218d436989f280df62e40378397183501be0908b09182201bc5f84121870a04821ffc1dd03ca528c3ef8385317204821ddd5f105d61d241dd819507850eb61ee80c0872f354c2d68b56839b447430d96f325161e6493c409f839a1e1c3c187850f4e0e5c3e087c3075a074c36d886b013e0ffc215844517fa346c65a833904663fe43048d0f33ce0e4c2698ff0888b1e143c387830fbe2ffc68e8cb7070a08cc0638ff91fe218241c999e71a2110ae59e87df1675106e658823317d10ffe9d39a34872f07343c28397075b1c2456843978e7e57c219ccb3b018e32d2157d5732a620f0a128cbfb19662e5c59c41cd8f0a1e1c3c181d3039a1e7c36987df17fa346c59d84a9085a0b441378d0f09822e7c40d806b069d073637c87870f061e145ff8d1d31722cf431a84a904de08cc68887a328be206c36a95c3196d061ec5798c30fa62d420bec18b00e1005e11986ef002d05ae61387df184900be0178cb8821f0eb402c40f188de04c404240ef8602665427c83dd01f63e24060836b03d20ba2066c0cd22da39348b840cd819a4d942c59358819b3934abf40cb8942349a033d1671ada458202bc1e900a306740cf81910196019c02b813320d60334432862100a20d4a066c1092d6e54fc180988530f21abc32a81868197015c312862103220adc5198bb90bd1019e0cf819100ae1894310816b00ce05f406681350ade159c2e4898b04a20ce415780cb01e2550408783ff0e7e1f1a065c1912c1661e4004816b026a15bc2b383392f9e18840be862501de1cfc3e083c101961abc63540efa85e2d44b0d80ee81970644b0598790f561894310830b07821f043578f8901962d440e643398f560e4c5af830707790abe31284ef053610cc11a42518c4a13bc3108a891bde10ac544862509de1884004810f04a208d420d8b5084a32dcc64c410f8df20cd2066d7cf00ae00b4096810f20d617341cd80cd15120abc15b80092ace0944d3087312fd2098c0f287df0e750abe01680570d6a1d24b4482af2fd21cc419c40cd804e13bc1e08749019a28cc004839680cf019c0c880570c4a13bc310816b02fa106c215c29b00220a5a20dc1e10f0e61e4a1780e6856f13bc14d8255052d05f6be58aab1239019e0ee819100ae18943108ec100ce05f44818865082905f61c982b709a63c0c302931b235a3dac993817d09490fb626d84dd26290f3e26a8f6483a707740f287df193501a60e9806884ab045422b8452829b185c02c855104aa1c9c24687df0aa21c9c0a68c5884ab185c20d805904aa016430b85ff0fa23afc7c18ed53462586429985b5128e37fc43997a917b9095621585ff04aa0f3c6f683ed1da9095675f87a10bfe28745ed8c3d161a586417b813b0a6625246ff82551d6a37ac3258444879f3afc1e78653029a2cea27dcffd18fe17d44dc44f98832573a27bcc5305f6305a27ac3dd12650cbe1979a2e89db000c0cd8a5689371ea4cd08225066209842f081a6888b15642ab85531b922492218c431088a4cdc2ac90c0888b156c2aa90c888632abc99f432b8656296c21883c309961334211c30f00650f26991932b09b63d9a0a7c3c9228e053c85c43c982aa3db212dc25b26210cb61e48ad686130c24cb241078612041a073c1dd03ca1f7c0738b5285871864b6f937d2ace1aa4359832d058628dc9ed81e90c4e15d49e6819d09e90b0e211832d0c32559c3c28e1903ce0b0a211d37d0d665b7c9f7835383ba11140f2432dadbe07740f298170b8211141a981dd302e1704312961b26fa1ad430c95672dbe0cb40c983c109364f6cc6e8396865b0774c0b85c12c364df4b6f8619065a0e5e34f839716a50ffe17580f700310d4e0ee98170b82586c9be96df0c320f140d0832d06a61a7c1cbcd031932334c69a85ef0d890d4e5a08b29165e2d4c5148b1885ab1f7c62942c38a8e189a143cbb928a106de48c9531084505363ad814d07fa503408a414d87fa0bec0ee81e50afe0c8c20a83fd02760534a3881b705360bcc985414d87fa04ec20a83230eb614cc2bf8a4d0f6a17d40a6829b15d6669cca541b7a8e20f8414d849f0bea455a0a6c3ff0ef21d6c29999c7128e66645f786110fad034e1a780d3029a1a6c3ef8b6e829b05340ee8b7e829b06dc5bc814d0c1e2dd20a6c34f016205345ae81b716f204ec5c180d30b1e232446288cd1202502c434828716ce662c5ba428796ba1dd4c3a878316d20fc450e866b04661e5c1a941b7869e02c40a680d300b25b7c51c8b6707ca06dc34d8aef16c20b0c5b541b797061f745bf40d3869e02c40a6828716ee2ea45b180592dbe2d9c0698b8d036e2bc2143c34f016205345ce828717521e7c5b18b770eea0e5c4dc82fb0c2e559c5788b6905aa2e320a6cb8516e21a6c5d540b3829a02ca275c62b12fa18b2129c25f04a61972273c78730e903ae29b86f50c0203ac38d872b0eed08960d581af1a9e0892271cc690f9913269f3839e89775444b0d862e896b612cb81862e8967130c61a8821104e502c4a785df0e4668ea258ca9b0fbe2a62254c18d10c9124e3e58ec482335ba408c801d8b82007208cc0590f1a1074b7486150f721ea4cad891d27de4f541d6811905e6) (ReplayFast.packedGroup 6 0x2d0465e84091a590086001813700421cb439587250076310c6868b41197a34b463e8273090627b4164403b8be62c640b5810518b900860108c43168232f46968c7d04e610041d386351cf900862f98b1902d6317464782c110350066009878728a628e448c80d1019e00a403d837703ea0bfcbac4013a8a628e400982af03a5004e00c8017082628e4a29941d0c2e527401086f915f6006439e8017319e10d41c996f3048e5a6402a806d00061f341cf8f512b1a11cc2208239049a3f64880922123c2487401d80d9049e004a036c61f0e2d0156a8887168033005ca0e86230e2d005e0ee94531472006408e805500da1be4a0e949d0c2e1cfcced862301ee005c04196d305d1005e24b961d274e0b3c037842b002e1f7c61e8bfd05e2346a037d3a7273a01bc3ef81e7274e03dc34280852c620484156819f1bb20f8a036ca3900320154b0e9453274e4e740ee968906aa0ffc128405581ee28e43d38787293a580cb4482ab141a0d54546401983ba514c51c811d00321be4a0e949d2fba185c02a876d0bfe05941f8806d143a073457b8b57168a2cf40bf840a839b073459082c51645073621581cd07e21cc4162813b09062a441a441cd966e0b1459f406d87e24e9c9ce82cf002e01b40e68273058d05969d385ff273a0b3c175801700da05945b08be917de0ed45f542eb943a2c0457f8b0516062c245778b071c9614dc261817f2dfa1ed47064055803252743b6941d0c2e1be4bee81dd023a514c51c82eb00aa2c0457f8b0516062c245838e4b0be6517c57e40559472514c0ee811d00321be4a0e97dd0c2e52743b682eb273a0fc419e849f14ae000c3e687b51ea22cf4ae2849900a90cf60ee811d07e228e4a2980190df25074bee8617293a1db4175873f273a0cf4001819907c23764215990f07320d4609d8c6e867b5f3c0a48dd900f252ba175d3a70bfe4e74167801700da09cc20082eb039a0b1e063959d2066212c3da9a7c839b10040e68cb108360b1c3da928c839b1004162813b197e32ec11981cc85d70b3c0b287df17dd05962008273018e56748198fd9109a212c3da88c710e63144ca483a717f2300c0d8872d2b5d01b65aa806d17ae2f645ea8bdb1c9617cca2f8bd280db101c11991e11fe606e406381cd1861005e0368b5517ba30cc00b8c3e80db17fc139840100da2ffc5f88b91180d01b60368d111a3a196c65b406d880217fc222813b039a08cc1a88d3102fe109a00cd39d067a000c0ee811d00da528c1bd86171ea23c1c3c3945301ea00cc04a833d06ee0bfc17a8a39093205e42ff97dd0d6a1aa4175839707560f1400c807b02ca116a1d5d39d059e1f341d58a1d16522d0459c8b5315e6130c4e643ab87562d5410f8c2f32fa30ea1d5c273075621dc427959d199632cc65e8cd30efa1eb4188439787ea0fac50e433d94720cf4b0195f8867b28e4be78fc105d501b60ee811d28a628e41a293a7162203249ce960305d605243e687b514ae0f8449886ab00da06e463742f187960b1a08ec025293a047216cc193032a3fd2155c1090e725a24759943b06e90a963be831084832e4c19e917717260cf40e58fd282f747dc95881bf200d027e04f811d8d3e0142066c6fb2bda009425487a707ba2704339950512ae30a40998742813f1f84028c0250952014420783072c1a50cc2be81d3045a07746698d3508fe24ba028c05128a628e40664051804a12a4028809f023a18ac31785ff0f8a54440ee83e503ca528c6698d2116a634d4064813b070a130c29b80c704823eb44a18fa530921104729411d80a2027cb0e81e92c360774a518cd31a422d4c064813b018e0bc47dc8fab02f63efa066c1dd0193115c690409f85862e9a028c3e5004a12a4028937d0c32170416186fb03ba0794a518cd316a634d46818d510f4618243aa8535046622dc5e583dd01aa3ce2028c5b100120794a518cd31a422d4c69a96470276031c22b838514be008c37d88cd08fa21a4acd40258f061e1c04f82af095200843c387850f8600943159593075a68a43169511016e0ecc16c4025891a00843e187c1013e1e1c3c187850e7a1cfc398839709520324313961b00a207a4b0e82ab286203341ee802507260a92066d541078206b414080be80a307a4028862681930e5c254848d00421e1c3c2961d0f86027c3c1873d0e7e1cc429586252a22125c06683c3033e032451f83930f6a62bc08e43c3ac3a18942958497019a1494aa08025078206b41408526804b0f740d08024872f0084b81848d0f0e1e14b0e87c3013e1e0c39e873109520dc40c881930726009402d862505560a9609186e30635016e31380cd0a56125a012c3932c3a016c2bb8627004a14ac24b811c80b7587431282ab17723c241c982a50c0a016c09d83970be62fc4c5784fe872f10bccd48be280b745a479384db1811008604f87870f061cfc1cb841f0042016c157c1dd08dd016e31183c30d6a1abc1dd8598804312343c38397083e1cfc1e1827b05021ad415787310006192c02d861b321e18bcc678020891b077404f87870f0611be0f287df08af528c5a98cd3002e35421cbc7850f0e0e5c0ee873d140a0e4c22b87df03ca0dc41d64457872655c4c809419317255c41ee8371018253cc2644397813e1e1c3c187850e7e0abca0c83ff283a185caf8839708ae01bc12493a71946)) (q (ReplayFast.packedGroup 6 0x18844c585c92eaa5a64159995f0f0e0854a17891d06a5039e02480e701ee074c3b840e78c4a1c5c0ca8865013e078407341d387c25d52024c04904d205cc1cd810903a6262c25c85c90b8a05cc0f484e50c42189422a8a33040a25d4cf997910536207c01482972882048c73f8201a9b63362091c1230c26183c2fa8d2683a70124134898b097217140b981e909ca560431086252c3600243c38d1f0e2e1f1c0e981e50d526374adf8029017e080422681230c1e083452342018fbe334a024c625009217141aa8717058628ca024c2ad07260c4cac0824b02e65a642e6862531ae1c5c15280570c420804000961d082a0794d30873f0e7a27bc52185e705aa01243ef8d34809305fc02486050fbe3482024d1c3239a43cc83a8f2f01c212b402442ad854a0d6c1af83570c42078415681cd285e1f1c35a81f7123a039a156cd1f04090aae48e82b6854b347c009820480d701ac25842879aba0fdc5a9425b9916318464995091939094643784dd09aa3c8a127c32d188d09361b9863b055a0ff2123c05515d902360468eb718b5090615a984b05bd08e641d82e284431e2c338420f83ce07a408d40b9817202d4107421f832a064412d421dad8a18943108286830301043cf86f5018e10f40c04209add20c720facdd108bd07ae0c6832a839b103c00941c9a7b641bc39a4171805a00c428d41218d661e342d785a90b8a5384668867281d739dc5a68f9280db05c48ab406b87de0fcc543405581d601b402a806b013e1f845628a9f157a3854540406b824201b400983e500d6073402a8041115e1a744fb871280d7015430496df002601b4020840f0962072453d8a7d17921e0453c869700d629da0e4c0550c121be400983e50082031c37a81eb297e14340e441eb80da07363ef8ac6839322bc34e86c3110265ba075c7df0faa2baa036c16500da004c1f28055008203ac3ef801915662a84302814681d701b40098055004a103c2588a251ab250bc2ff80410fbe00645598abf15061e0409d86d10be61c6407591490eba09b41d9953f069d059630c85c1058618aa02ac055095225ec30b87af10ca00c4ab398172a6212640b287e1150105963f08abd15be382c56641278822004a02ac7df15a9010602a804107ae04863ef8abe80ab1f5402080550f560f541eb83c50f6a1f7c1a78aeb02120c040128013081e04741f48a83313a12c49b98018823b5b7c04f40d584f61eac4ee8369042a1252020c0550b2e03541e2811d060e66d45b2811502f201044bf82210fbe28ccc508983090a0eb452c81f91485047602a811d008262141b883ad1465047602a859701aa0f54012809f2dbe26ec34c81ea82170b9c96840f5830a620a06ac055078a240a066c133021237ccb4c8cae80df04cc0f385cb035e563405a806e812b1b6c4b4813302121a14ca3810b00de660404a80b9024e086cca240959ea206b202ac055079602363ef87d518b101fe3d986e1017a0232037c1330a82150c16e82ee80ab01543f086f90d3d015602a83c50082004c20889e7145e1f8434f86db041101b63f099b10d3d01563ef962c80830f540f5403b9016072410e402386861a1a00cc0231676006461e8d230796015450a804117fa139c01d8d0e8083006461e8d2307962cec1a283fb0082346a02ac8eb1a4500ee1668cb480330064011cd250faa348a00ccd230f3e12a404f8013004a343c207942f16762ff42ff8cb50672130c011834f09a60e4c1ea82f700760f7c56786d3155a21742168ce11a2e006468d403ba01a4e74b0d829c8047004c04f8339081e2ff459d84a91a1e348c1ee8301019a01acc4e80d51a36206c11985f31fed008623e86673026347200cc7651369005e58589b88027514c51c81dd00261e1c1bd949d0c2e005c6698d2116a6354469a84c3018e1df4241847f0fb6008c11688a5026e0df4a05830703fe314a00bc01306f6185c3c3949d03ba514c51c8019004200ec7a880170932015201dc0130f0e527404f401780261e1ca29802101ea52741bd86172fba1aa40ee8a390f4e3c1c0c78095002e1eb43d8806d0a1a631c01d406d8dca05e403781210be200ec274810500da329c17a82f90afa15a45ca89f131963b32037cb55185e0e2c61d406d820a332c1528cb2802f0084009837b0c2e1e1ca2980f5031e025451c8f5109323c1c0bc8019293a5f74372801703ba01b4037811d0c5e14340908077262e01fc14587cc82430e3459c411daf721f32037c6a90c461eec16c98c706ee0e5cad4852905fe0afc6398b94804300640098787293a0dec30b97dd0dca1aa400b81dd28a628e4b0680210c4601bc08e806d02fe0e5c8da411d9472514c0ee80132fba0dec3c3949d0c2e0064b0680170d521b94010862300de1ed43d8803b12525a4c08e8a1d16aa087c6178c3b0906068480f411d80765a4c0bf811d16962ca459c81a10906469a08ec17f080200ec8d281a12d2501be3548c43168232f402a8401018e554c4949033205e40ac26a8c7c804300840378c43168232f42009a5e80df01b40bf91b519223f3a036ca1d16aa087c6178e3b187500862ff87ad0f6a1ec4010892900aa01b450e8b55043e30bc61d800309061df409b802280db000c0bf813700da2d2c5948b390906130c3be85370a2a46c41d286a280db05fc1208401088245f202acc431a1a) (q (ReplayFast.packedGroup 6 0x9a4ba2402183ba0094199827b07be61ac1c9808f05e2042c067830d10660eac0a580210fe6188c069402184f60f7cc35883303ba0eac0a5802506660e4c04782f10216033c029895b061a007c7278d650062102419689350cba034c30f83bd1cea0084063842b08a210e487e4451837204ec90287b51611008680b90111f5a40543da858700410ef613d83df30d60774178805312b6007c0c48449004a393c6b28451317e023c1c980310812042c06788330756052c1868333065a197452289350c3e39d43ca89d4865b0bc4311832d0326106c0f2822704c502063c6853d0102170c098813f0aea0ef4ac5447f836e09ec3d5834907ea1124627447785e253340f2898a871b0c1caa081790c1617649cb81dd071a0adcb0c87d51d210e3600f838c88eb13ec69b8c9d0bde341a1c6c3072be20f94375954133d21f643ea8d53060a109c727838c88e7172c2e481dd07ea0342234c7f71225000eb3181970005115e2f78ac88533009404f833283f70bc421a845680db01b414c904f03a245c2030c1fb00c2452c0e8902687970f2c06883f71421070e03481c303ae3e92233d131232e071480642519d5e09440dc903b09ba4122128c25122cd111e30b8416877b111c7bf42ef93560bbc09684670ae50dc62e0847508d215ca187c37107590826164970904120c3c26242098dba687cb8483bd030a1312047c209011d0b763688c4c84130774c5787cb0faa1f7c10682dd08862f8a047c08f1e05027e37e809e80a30824028420f841e014210ec21d00a111bec1d80508043008402843ad875a0142085c10b00a1016e02d805081df03bc0284095812a014222fc47700a1116e549805088af12240284245848a0142176c2ed00a103ee07d805080a7014c028411b82360142060c0c100a1098e1318050846308c40284335866a0142226c74900a1110ecd88050887b668c02840e381c6014201ec03d00a110d64e78050845708ac028442fb4560142216c9b700a1109e4358050884751c4028441f922e014220dcf4b00a1104e7848050881f3ea4028440d92120142204c49d00a1101ecf780508807604c02843ff977201421fdc66f00a10fded0b805087eb1a1402843f38f7e01421f8c89d00a10fbe7038050847b08f402843edb46a01421f4d9d900a10f6e9ad805087af602c02843d5b3e601421e7d87700a10f2ec67805085fb0bf402843c3b0ea01421dada7500a10eaeb6f8050874b6934028439fb4f601421c6d93900a10e2ed24805087076774028437d93ae01421bdd7db00a10ddeb51805086e7517c0284357919601421a9d87f00a10d264c6805086875cc4028433dadc2014219cd64500a10ccea178050865b1664028432b8e1a014218ec70b00a10c3637c8050860b1bdc02842f18db60142175c6d900a10b9e36b805085cb149402842e38a5a01420f2c2e500a106de2958050830f1c54028414d8e220142069c70f00a1034638b8050811f1b8c249805909a662bc3cf82e3318610641fa8ebf036e0b9c0698187011e0344a988950811f0bcc063901d07c60a0ca3886db011d034e5f9814d01a5023e063903300b215445128fb1011e5f7c00186b30c461c3a047c0c7203a368c0f2894b0dea05e40cc819b080619dcc0f8ef302d613c4270808f1cc50b9e171841903d50b8e00984a9082106de0db89e085bf0f1448182f285b31d4416c42dd8b9e049c04f96df0666134c16e8041315d0b76c5787190f260b663ae834e85ab0c3421142c98312567a0a4c149029601e415c42c78c0e246a034c1d500d101be1f0806e81ab0f6c06a40f587ba03d2162c5e31ac90a1e641947e850b063427a40358d7a00d20f2c40d0de5054e2658152839f073c64441658c12237208ec30718910326020867c80a307943ef8050811305e42674051819202240288a330c32059470c8442819328cc0288165023a1cea044c0891aba04640284089850a014604481791a42334c0288d5d0ef218340648d350a6e0a1c48d40c9819206340444051819201440e68c1681932d4c6908cd318a62b7469a80c91aba0224a9880c70c1e185cab3905f1aa21264a16408980a2305c69080891aba07346298b5319a6219456e8d348113334c0448b530193314c3788d210c1a1de41fc87bd128e21cca05894b1202213c3dc8051182e5ea406395f316fa105c5e5892b15ca34d411695ab0f520c146a3885903ca54246a840898de23484306877907f21ef44a5884f0f722d4caf98b6515c901461a2808900a23572044c7b901120792028ccd31a42528c0288d350c2e559c06440518c1e004c1f280510a6e04ec62984f702fe693c430863103c906deb0d81b6858713143b542c1b4621ef2157c6eb055d0ade3b7877900310ad60b497b909d50abe3b78d52855b404c89b81b924010aae4c09212854b0e0c17b8ba3027621846f2892285130a2487d429f80260fe41fa8b5b002625ca106c3fd0fbe307a102ce7f1bda33620e9cd4d15da080c5e841738ee61e045f140e787da0f3a033c25100cd01260e980e7009205cc102898b33da28ca102c7bf146505ce0f481d301ce0124310862502e61dc413585c50972015ca1d82b3042a0a7c15541d3809205cc0e983e12875074e10280e781ce004c16180570f4e012431081d304d609a4c2087c70e621cfc39e834116bd074e16180570092) (ReplayFast.packedGroup 6 0x3ae1b981e901d6030468f88e309220ba4766808307c6040c544863b0159040ea11857506f2107c3dd81ac81d703ac08180c11a3e124476683e30c75040e0608d1f09223b3454440eb81d60304b1840eb86e64e74075932b032a25ac501810d2df503ae0758193034246ac99290bb0956056c08196710b7d03ae1b980eb0f76280cb7d81ad021b0424a72829307c503ae40e80eb264a45243b490ba81d7356c0608d1f1d9a0f8a060c2f101a5005e2a88319002d02b602283191a0d02868cd9013038a44da04cc575046a011204bd2d3063e403200bc5ef002d021e31180d080bb00d400980d10c460172032c4bb00ca0b2c0ca807383ca15742aa8f9d20ca071483840658f6a026c127406383be079202ec0f7082100d6100806300ca069cb3181a900261f0c1d581d9061a1e9c1b980731f8203cc1f181c1006a025c084802b005202641a482e72f2218bc251903910e2017479f89670aba01142e48a2d0ee20cfa039c37301a20fdc30f82e3036e149c1f1841f0056009c2ba854f04c2288c341406580c6004c10087c30756076418687a700ca598c9ce81ab01a20fdc1f182652d0204cc09598b080cb0c341b983ab2f9e018c0ec887100e6019431780d305e202842e480868143030483582e880cb0b8c0db89a70fe6021c21f80650f2e11d2043c13102660fd454483e301d501ce1fb8e5b00e610dc075407387c60cc43414063840207647838073032e018c31787a705fa3d441628013033227ac050834904820c344f2840f05ce101c25a83ab2fda5f3c170811f036e0fc40bc87c3010e08a45448e39055636b414e8225037a154412580ad0f2a2644a36805502be055414440ad9d624aaa051c08f072624d2043c7a70266089414e4073840207647a883ab00c618bc17e82c500261f0c18687a700e604244fd832b081e15d4086407383ae0f2c1fb83e3035d018e0518201044e06bc1d581d91ea25f4c30f97af1e0e05e400987c3061a1e9c1b983ff01a2034caa681d703aa5484173971f062604241bf90392f2226f40c7808702e6353c2a88073103604a4031813902a2147c45988b110fe200c0568e691e3e3ca479084871e29054677a8157220d04a61bf82e102523bd40ae84250d1a1a22094c68105c20af428f88b31162204c3fc88030252473c0568ee503723bfa039c37f0416019c0a88251037237847328eed1dca01cc77e41738d02042418680d305ce55341b983c503b2537400983e507561e9c49c82610e9a15ec2dd81a505ea08ac0b9843f041505ce0b58045103609741d4853302e621dc43a8901124a1d6c12d422b86fe0b841568235057a51aa113c0a30402187c00987c303b20c343d3819b147604241b983ff03ae0342086cd4f12721042051c20103b23c1c0cb8013033227ac05184131ea21e9c18689e505ce40e4178861f021a39e41d597af2fa605bc3e182272f225534b8f822b026a353c112893908c2206c6b782a102762f8c129c7df17c908ae1bf85510266159c2b78b5f1512069449a843f21fe483c906820b1385089e100861f01a1080607b812683cb07940f7855922c246fc0e2903e83df457c81e81c5237907967cc9061038a41b20efc96b0ab6419c7cf81c520e5076e1c9808f0fe501a689c9015038a4672029c06900a507661e18013004a17f20ebc1d507c636ea0eac293143e06ba0e1c3e31b0107060d38fc13219069612982571ce90576825836f2471042e10094db13c503de3c3833281c75faca1d832f2d0a284c1b181f681ab430c10240c78646105c1f18a8905764072060c0f708e101f680c92e703964682034c1c300d23ec40e0910080a711a41ce404f8bfe07bc0eb81d51f5900c6b40951f096a11cc03e40218a86562a00fc01f310a0f7c13d8021013e61ac1874021803e62140c499e704f60f7c9e888330f56077406080fb01de165c4bf81930322035414d815d002218742258296803f0f7c13d801f03ba0bc4010895b006207840f38115053606942608b6502f20624a668193032211dc0f28263036e013cb7183e500a6038c06395390aea189c18484490bfe04dc102842703b212cc15d86e510462084454940b0a0e176c26d85f305b6357a071c1dd07be09ec018802116ca064c13182f112b6078400f829b02f211dca6681e5009e5b8c1f28053042e07e408a84550a6a17bc52c838d27961212029c115044e095407182bb08aa076cac8890a809f0774018802107be079c5b28477036e09ec0c9826305e253340f28189034a007c14d808f332a08d416a8463101100c64ad8021003e00c4029804f16ca0624cca861d0e721cfc3a5837105a9013e01880530bfe256c01081dd05e2007c1ef827b060e5b8c08a829b094e55041f284c102f2013c0d7810b06a6081430e82bb0b8234cc040862f132e4f640d2850d0892304c21381370dca077cb09850682170c1c253895b018e042a027c3072a82129c4ad801f07be09ec0cb804f080e042e23f862e80a7077413d83df0216033c4ad8021003e045414d84550bde0aec81284391fc1013e419861f319a031c068403184f60f7c0ee810b0f56033c0189541016e1ce4183859f0c5500c60ee827b07be042c067801f00420a6c4ad81150c5600c411581e5018e115415a804e80630f7c0ee80310312007c0298e95131e031e2e485cb07e9014e1ef829c8063)))) (q (q (ReplayFast.packedGroup 6 0x282051c189050203f2050c041013a00e41e980b0813b01045e883d315d9026ea988a890122594407e86af0d6a5e544e981dd030d025eb8196b9013a03f2048ca89013e004a045d20525ca06ec89d407985d613ca031c03d02365cca030d3ff0675017631697b90c5d0076bef801c80b31af413e827913d1014e30a800880a3087400e402983ba007600e80090c46007c014984f01a100a600e80291206002431086230c2a185c02983ff053611540cf981b2c360142029d569317617aa00ec029003a002431186150c2e03441ff939d082e17acc0d83230ff608bc39b83d705360aec6118998803b002430b8455003a067400486152f9e00a402986210c46185c0cf805900a60234102829b0f4a12fc02e85f500c2135426d84d91afa3cac7bb83a30742154c2ab84df056e2c92030c8e70bea12fc3d285530aae155426f91bb1d763dd415b86f107460e84270965680bb019c02e841704e90176033805d237e0244b0d903e80bb135c20b81c680b30a6c1e4805923564c947b4808b26310166073855526290076004802900a6188430b84170039014ec6c97a70bd501460f2806309aa15542ae90d2808b08143a387d91a4e120c6ab4029831a00240c886210c2e00a422a8447003900a600486152aa600240c897030c42188c30b84470646035422a820505760afc2ac9030803b0c8c21840098f52002448e81e7312600a4016802503ba01e404b805300b210742a2878d00a225e49f793d505e604d400e876b0d5a06540c9817103921964109898b06ae0e6c2e2805d059601141e483910f3604646844053812e01e40128009123a00a4b5c802d31265bec030823700a6105c19181cf032210c422a4053b126025c030823703ba0094004891d00525ae431297d307fe17a40c982050536014c22a40618012247401696fb03ba5144030862507fd025e0ee8009087a064cb7f406180f20094004891d00525ae4b6297cb05e60654030407b86060f84178821513de283a03cc1dd004a002448e989303ce256ca14818d050a282cceb85e70bd21cdc35986ad07fe08dc1ab86550832091411d827e80c3105c03040579bb20342029c123052d00769f7891d0a8a048402c40098012043cc4993ef123a5ba4316862b003a171c3b581dd05da084c1ab400980ae2474014862d2d0202dc029818d0012076420b40098c562474014862d2d02015c05b818d00a6002420b4057923a00b4c64862a80732bb43ec8ae8804b07740094017841a1f641fe4013802e073401c83ad011e0a641d5801f0726015c03480130c36192ca0c814b0c5e0bf40d380270a4d004e1d681cd0726007c0478013004a0eac0ed8185076e0ecc05187b500f20a746b782e921fa099c22188f523a641ec1468f3280f30e4c3d383f10616110c6dd829c80d3033c9ce807b00f210b202bd20500ae405ca988149233e06c489d4057836606e48cf9419227500e60098017053207341d5830d2c3a586c310862306e6106c226803900e6023c1c98057215e44ec97d9301006a0404255819300ba554c03492f70aa21942039c3dd064d015e0ec83ab002e07a400982990c42073418683730c46106c00f844d0072586cb0e85ff004a0f943d3808f0726015c0bc81950326062402e955308921b0436180690aa2025c03987b5003255342224097829e42947a98097226101ce3da807301332ecc1e98ad680e701cc2158cb71a322b4431989f280e714dc0398b99152a2bdc21b826f02c901ce20583d3096101a63b597a70d15015e1c9801f07ca015c3b580f900d206b423380bf0f6a00ac23c90a9137202b46718ba917ea1e8c29b8773054901a60d083b10e9a5e9c02ed0a90131015e03480a1095630b42268551284615d41e0955303420b8478280d11fd20ba43ca824b28da036c0708ef080730a64310961b039a58740f380250f4e067c0c8953f0782023c1c987390e9601a423389d10ae6554caa680350f6a38fc3ca8fe8806b44ec80b81c5233d005e1d58013061a00d40f3805d2f9e015c0ce819f0322005c20884bb01ee01cc03286230266030454440178886017401a81e1033a005c01c8133023e004c20881d9061a03dc311841b00260f9404d82d90fbe1ec41a780eb0be62c6c0b5810518bd03ae6228b43197e31fcb2a84bf0301026e04d8c471a5634dc5a2838717661d84b2a4039875607644dc839f008a0c646718c3705622fd404d80f6802f00d41d5805d00ae06440ce97cf03ce076418687a70aa203ac1cf80170f0e03dc31184bb08361dac46989d11272112c086810300720c642f78d36820716d4081410d8aa2206c18c85ef1a21040e0f787df013634ac22c8c80802f005c0b580390d36094a075c551006a01740c8819d03ce004c20880738756015cbe781d9061a1e9c3c380f70c4612ec20d876b11a6274449c844b00e6024481f904901163be2048c091038a459c79284a522c101ce8df8f2d1f9e2a9c8e04065a29246ac0e2902480bb00d40f481e70756004c0ec830d0f4e017410086210f86188c9ce841b024e0dcc07585510ed62834032807305e2347c24882e91d9a020c1f18a8908f60b2a039c551070627ec0314065802608043e1803503ce1e9c1d58621061a188c20d81d900ba049c07585510ed628341b9939d00ca0bc41c189fb00e501962a8862103d20194174808308f5) (q (ReplayFast.packedGroup 6 0x16626188e103fd00ce0ee80c0804b09cc08c401b820615fc00a810d001604841a2814b00a668fc07c80ab059a046200ac00b02420054699801f029e040431986cf0206014c01240158206005400f81010036053c3678633004b03e44f98118803707740058121003604cc1ee84651852028c107821901ea00ca00dc015003e02dc08c810100160484a89809f0daa0734081811b01f203dc1c4812313e63a1cc8a8e6a802b0c1c0058121141614fccf4818d0bfe25dc2f58101023203dc25e81030dea061caf9884b10a2210ca27987b0a16053c01280448017006c08785330206154408580a1029e002c082811b02e61e72005c1dd0f160c14050814f0c660164005895b021a006c085810f0a66005404f8551023605cc3b9955d00020b7c07b83eb0ec60462050c1dd00b2002c4ad810d0036042c2a8810f0206046c0b9875501420414ad5837b01ee04640c382cf05be0be437a800c81431e9450b82f92b5603da02cc01b021e005404f8103097e042c02c810509061bb408d94cf119222a40c3850a80b307740058015013e040436a8103060a1e2c012814f0c6601644bb810d0f4a09c43398119045a141202cc025029e04040de80f7002a027c40b88fb108e1b5400582df051e0462012c1dd047a0decb72833c8037014c00540158016014c0ee800b002a4e3c2a882e5087a064c317838b012a173200ac1dd0aa2002c2a28173021e152c2a6873d0a621cdc08d82eb0206042c00a810511121e74464814f109e195c1ea801b042e0464af98100803707744c3843c802b077417583050ce608fc06a801b0065002e08d80f9002a002c08680250312027c3aa85350aa266dcc33818511be072417f88bd07c23d62012c10332a2028447280f728961ecc24581008017077400a82e70016043c00f8307004a027c1729a1f06e60344b498c2301e664044718c1304fe05042624025803e040407c81190206123cc79401583ba002c08780f90a6a15440a7876b002a009404f80a5014e0164086801f11d225741ee80fb016e5e9c1b48491185501660ee986702fe072452c83e100b207e413140a783ba154407c8015075a043408c8e15020502960ee814f0aa203e429a800b021e1dac00a8025013e116436682ff0c66029c531960103f2226c4f783ad021a040cb6e8118804b077417f878d05ca0f3c1cf81010176029417e810303260684267810d004a6732052c1dd05fe171c2e2834b010a015c0d1819d06d60a7204ac1dd05ca0bac06983b5017a5a4a005c1dd0afe1544005808382460e92005c57f0aa205cc08d877301f2062408181dd0852002c082847d060a088203fc7650dbe548c0f996b301720bbc2b681ae80f70d3410b80e280530574071400183ba00041e7809e800300a40ee807f03ce01ec0fd815f003e07741f081090266000404a813b010603346f98243014901fe014803100fe062e04f815f822a17bc0d2407f803e0f8403f4031803e07741f0806f000218bc2e480948053073c0e98029013e014ccf383e1034a02342fa815f027606c41c7818b0062407421c8fd883a7077421141cf82ba5b12000c06f07c200040db835707ea086cc20834282bb002430f8472804b01040ae4013804a004a05bc025016d0736012864081470094051409d804a027204bc025012d00e60128038802f009400b41c9804a091a0e3c02505a50116012804481fb009407e40c7804a031a085c0250215032e01280ca838b009412641bd804a074a0ddc02504a90236012808c837300940f640ef804a03ba0d8c025057506b60128480822b009408a41ab804a114a0d2c02508a9063e0128204831300941434187804a0a9a00ac025002904f6012813c815700940554185804a319a0c0c02518e905f6012878e82e7009426f4171804a1ae20b5c02516f505960128f8280d70094035415f804a52120aec02515f1056e0128aa4815300940544155804a081a0a9c02531410046012801082a30094a6b414f804a35320a5c02514dd05260128418828b009420a413b804a105a09cc02516b104c60128d4a8257009466b4129804a3162093c0251a71048e012861c82430094685411f804a307a08dc0251abd04660128b5a821f0094693410d804a316a082c0251aad040e0128cd88203009457640f9804a34ea07bc02517a103ae0128d0881cf0d9c0ca803a81c71d947be82ef025a05f2039c0730759036e286837681ab0f54060d5530805019e09d8018802735243ec8d4c800707740ba800307e61732001c1dd02ea01242d8826b135e11341ff800300f2027c2e6880d002618b425c8109075a0cbc22a85ff04160f5404680c1022a1304485943d0bde2394242944b0eaa158408f82b3034e0f840bc805d15b6019c0dd9574818305d42e684b9101a5c4413580490f52054c24d873d01c61c742f5400383ba09ac0ba80f3010a0e2c25c89af00922034060826b01e6021408483d5103e0eb41cc82ff00260d040958145082e000a060c96f01a102de57682d116b502b662b8d0719aa654469b40438f1a014c084859700860e5435d812b146902862d996ce80870f8451789e70085027e05680c1194202dc0098c81013e05ac0508b1c81830a6c3f08012816f185c00440ad8f720a6a050c3b918c10266020809901420f4c22b8ab481432ea42f78b888133010404c40918122) (ReplayFast.packedGroup 6 0x8c0a085c1026a009c076966312a9009e0ee802f0046166c0b485c507ea0c4c00d81410b8204d402980350c5a0d640dd81b10421008e01798c9022e009c01681692bf25f3c01a83131f820a2c0e0822301764e3c6c182b90246008a01ac313332500be189802f006a00dc730880d0c5d00dea8881dd006a00bc0db835505c6269c172831310e21f3401d8d810766070a01ac035006e013431187cd036204ec7f0843909c501360ee802f006e06dc00d803500120d9c036804906b60d7c19c840d0022016cc108018806f0774068403583ba00d2017c1dd00d200ba01ad51101a100be01a83130f9a00bc01d803707c62a24c6840378866138a01ac037006900ee00f813a806f07740f380370c460d5c073803b04ce019a01ac1dd006e1134026803501ce013a01ac1dd006e01341ff844d0c4209dc777804f032a067c0d0803512d63ae4780807902b2117456c8c21003a0384c07857f0245013e0ee801b062602cc0c8819d00ca098cc378a88809b07740f3801b0922007c0fd813b1f6500de0ee81f5010e07d400480e7007606440dd8316805f11ac902401b8626052400d801f006e0b24030806b005e13440478393009a593405f80a1066e0cea026c08f07260a4419d808b0136136c7a9402f83ba01ac268801b029200dc0f5801f009e00bc189839303d2188405780d1089a238c1dd83bf002e071439c8191009a048cac3809880d7077400d8149006e5c24017809f07a2104c0358193089a03f2035c1dd013e00dc00d81492e120f44209801f062600bc1048229011e0e4c03592cd0126026c0cb818280d7077400d801f0626052401b9709005e027c104822900c2023c1c9806b31720f6496d925123fa12b47a6820301ca147c34a81f11166224c347865f049249dc11987d102b5018601b81490036007c0178313011e0e4c97092d300d60f64c5c403782920a7c00d801f029200bc189808f07264b94970807d03ba4b8497484ad013e018405d81a30342429c8ff803702ae039428f88b30cd249e447180d080c3077417583fb135254c4c87819500c101f626884db1eaa59340cd81a10305006e0a48313011e0e4c57d807d1512006a03ec313011e0e4c0a4802f15f64b940ee82f125c20ffc0699565060a063c04f84db09aa3d5496e966327b62db2033c1910165013e0a481dd005e0344189802f273a023c1c9807d011e0e4c033804f192a5e643144067a0324b9c0e881bf227a3254903402f83ba0b94189808f0726027401780a31422066c00f814515f647fc21c92cc805f0774172809f0c461894b818c9500120c6c00b81bb02be4da489e802f00cd028e0ee82e3013a028ca8f861f05ca063c00b85ff02f2027c189808f072602943259419052215fc02983c501be0454716800707f21bc43bd952b058e4ba497190a70a7612bcbcd40a5811e0e4c19d80df028a24d400f80908147077404e82e30626023c1c9951f075e42b204ec1490626023c1c9809d0c46586c03ec009037601f204ec313011e0e4c04e864b034e0286b318182813b0c4c0478393068d01d60ee80bb00f101ce2e0812280e3001c15782c080b314dc2eb403380a60062014c1dd05ca0086091862680370f8c96640158be606e2005c1dd07e65b0c25b80d0800f002c0b880290242006c1c980150eca046c08f8385000e008429e85c12b0e36a4190862f033254443f940218236002c0b880290242006c1c98015023e0e14a8980cb144a62e40a49132800f046c00581710052048400d80f70eae047c1c98021013a001c48180f9006605b408740338b8218ea014c00b02e2046c08f80a9004b07740774015802a008600f800b02e100560ee800b002a03bc0b8401b83ba04cc0394015829e03dc005811f05ee04041c0885d0231002e08d803301ee1d5c00d810f0ee6002c07c8015021a0be418881188017040c0ee800b0242046c012810500425f7c0bc83e9006603dc00a810d045a04640c382730dea1004a80885480430774014878b047a0c1435684cd098e132c2f18b8f047e01c421a812d0042262c0e0845e80531e2c48e8e5128a100960ee803301ee006c0878029029e542447e88f333ca04042118029029e006c087950927fa1bb431a8015021a1e9404f84bf0d9a00943ff402983ba002c090853f006603dc00d810f002a04343b29525013e0164080815d005215dc2b983f1020e03c202cc1dd097e1d9424186ed0c6a0be43d28271079a1b547a7975b105221040bc944f2f965f7c2ff86b301b6140a019c01b021e0054086800b0242040c08d8059020a18d437680a1039e0404019872d00ea21dc48099032a12027ca89814e8067002c09080a1039e040400d810b0206043c02c810509061bb431a80330b62046c3b98015021a1e742c6814f11925494c81809e8143040c00d810f00b2041424186ed0c6a00cc2d8800b0242046c3b98015021a03e40e6853708522eec3ce80011192053c08099032a26027a02cc1dd001604840998109003600cc2e4844f0b96040c00a810d0f4a0c1411e878b01aa247c22d8357029e03e408c9917045a0cd431984c304e61bd408086cf0d4e5262019c00b024204cc00d95392d860164019810480b30774081800b024204240998f7d01f2130c00d810b0236043c00a810d0dda120c02c88a91202140ca84850d029e18bc173820f0cad))) (q (ReplayFast.packedGroup 6 0x660138153004e1f540dc87df008200bc04f8bc90c0a0062013c02f013e06940138114805f07740414027800e1f640e6890b0fde253466a800707f20adcd1d4017812a00bc013816f02ea171c00b809f000a063c5178a7f011a0f141f0801e805f009c0b785cb02ea05a400b81e70faa00140d287df145e29fc09481ad07c2015404a809f0bea20d40fa81790bee21c2013c00503ba005c0f38a2f02ee0f141ee83e105fa027c046818f0047007c3ea87df00aa050c09c401f897e0fac3d2800700720adc37884050daa09c4cc68946802f077400281e7003e0bf404f80230faa005c2fa85f302a65b140dc401783ba079c00f82fd013e008c36887d5002e00141d6808d02aa063c25f862b0bfe009c0a99a3f2d8a01bc00c811500aa245402c4027808205541f38be7127600cc0dc402383ba079c00f8017000a0eb404682fb07ce063c31585ff025e001c3bd86f10f7a251c43993f100720f840d48179277a0592002c005069e02c43ef8006803f00142e5801f0162060200fc1e70b8e05a40b7817514fe023400b83e702aa00640a28350803b14844c58dba80370d2c600401583ba10f40cd9408801b077417f82e5347e04cc01480570b96172404283ff00e900161898005012200341e38005803a00ec00280090046027c00d8015000d006e00280090036007c08a401b83ba007400280090046006c3ec802f08ea0c140fd822101fe00da00fc607031d003600f808c800b07742ff801d003e0bc4189800503ce188c31081fb01a2034c167943b0dca009c01781290272071c17c800c800b007401d809f0046007c00280070f3e00d42f985f50da203ac09481390256049c0b5815d00f60be41d382730dea12fc77b8130807702f4016403583ba001c1f78023003e027c2f985f503720e5c09d80cf034a06c40ae90310f2a40da002c005005a1f640ee801d0bfe008c00d802f060a07ec110803508ea020401bd553189d00d60ee801b0bfe0074178802f060a088421a801f00a602341cb801928b2063c17c81791df500160ee801d05e217fc011801b016a02f4b3187d9005e0c140fd814d04420a54151803508ea014c002803b15e900d603f846d189d00be3ea801d003e315c5ab86031aa5009e1cb813b0c7900760118313003a0f8c013802d013e0e5c09d8f6309b64c34a8880c6805b07741cf402786260074b3180c6803b07743d5802d004e014c4818315031a0074079803503420ba41ff862f2fbe41aa00ec1dd321e0c4c21e802f07fe044400e81a6805f0774011843d0362027c9ce800900a6643c1ac83490c46132c145803d1e7e1374358402783ba00b416787ab004605440178027022a0114209809f0be61304003803706b20d24d18846f04da004c4368038806f008c08a809f0be6001c022860b006e077400d844d0626643ca1d830703d20eec24888e303ee0fa401f819f03220f0201fc3e503c2027c00d8e450c4254e401f81370362336c038404583ba006c18387ab006a113402281a10649011601a80378c5e01cc316403583ba013a013c1dd00461acc1ff83730a1a009c04f402f83ba008c01786b306e6062a017c1dd062600b4011990f2876006c183802f089a00d404f82eb343e0dcc20980750dca0c140f18c2311c60f940fb818f036204540dd81a5098617c4038894b1152142c0228495182623a40a082c2806b057c011402f83ba008c172818a805b077401180d107da143417281b7013e00b40af81dd013e006c183802300a600244c4818d0bfe063c0d881a507ca17aca2c84bf0bea1cf4003840329a222aa016c1dd07da37d40ee80d105ca027c2868023004f063c0d88115037612fc2f980073462141c45687f11d2257cc01c402383ba008c1ed802f003600d4016836106ba008ca888077006e5b8c01383c7143900de0ee801b005e00d41ae802306c200b4a88807702ce0d5c134824b068a0c4c01b839707c64ac4946926120660a0c51e80d9047100dea88811d02f606c42208fe0806b00b4a888023006a188c0d89007202e10ec7f04035aa2200d42ff8009037500d60d8904e805b077401180d0804f5b8c016402383ba00bc0118035004e07a401b82e904ce011c48180970166064407e844d036206ec311904e808f008c0cf802f006a009c0f482e904ce033c0d882d71f3d00de011802706260f8c544802d872e04ec988402783d2007c01d8397019e06c4819402383ba008c017803500360c4c9ce862b004e00b43d5801f321e16840259205248248ec8c18fe104be05843cd81cb008e488c1b68a2b07d20aa401b80c501862caa025c1dd004618ac0178313273a009c016801f0036643c2d087ab006a013480b90511f9e41347ef825f0f3606d4819836d14560fa47fb82a9009600dc06e80e52092013e172832b063a249a01bc1dd095e00da026c1dd005e006c02381bf0366035c8cf91cb236a471c12f81610f3612bc1b68a2b07d20aa401bd63328da190c2a8876a805b00b401d8397236a488c0d99032805b0f8c5449025235606cc90a4027804618ac9ce802f004e01740ee8313036e0c740168231018d00b60ee831d05ca00d400d831302c664fc09187a90bc6075a013c1dd031a006c183802f003e00d418981230f1a04fc01382e3036e3acc1ba83e50766024496b843f330d009e02e802e804700bc00d831302d2) (q (ReplayFast.packedGroup 4 0x14c0018005039e001c04f818f011a00241e2802280130774003800900020014b6286210c3e073c0998dbb01a1001e0ee800900020014b62861f021214fc0998df305d6687c21e800f002a02ec00d83648003004c000800392ee0012000c13b03ba004c04683eb034a0014003800900a6005c00080510c4618841759a1f087a131c10f96b9034260647c6400183ba004c04683eb031e069400280070012014c00b80030002006404f843d098e598cc0c84ec803317d400f400383ba004c02980172446110421f92b125ca09ac00183570c5d001e02080070fb258c40ee801305be010400387d9003201442108439000204ec911401983ba0b94ccf96308027004c3ea8025000a0bfc08480190026009c04f878d063201040dc817d05ba24dc02f87df01d604a419483dd011100960128012804f004c0138025800a069408a87d50fbe00940648128804f001400c80130082010c02a86d3034a0454457818e8027004c04f81ab03ba001c00c8005034a04543ec818f0212009c4a3940b015a63dc077830107ba05e40fe402783ba001c3ec83f90dd6354c18283728027077400383f90032134400281a5022a1f64084860b1216298453288e111be1fbc47b88a9117a25343758d530f120df40c780130de204949f195a50226144c28782592bc1) (ReplayFast.packedGroup 3 0x503ba000c0008017347e04cc0039423001237641ab80208013077400080072b1a150409994232d86000c1f89a3f002e002c04280570052018a003c0010266000c2e48007001a003c008804900624e340d78a11001100460008003000e0034d1f9583053a1d1439f874b0c4204f40088f56801f0774217400d83ba001c00085c90266000c00b83f5003a1484a89800d07323882003c1dd000217240998017000e0bac1729a1f001e015c04280bb005900260ee801701a200040998109321a03a4611802b00ae11bc3a59980800f027c1ee8001011a0fac001811507c20f14d1f8011031e051c00f40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37709 : (runProg 6 (evenMask 217) (s37709,get4 s37709 0) p37709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h116 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37709 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6975,(R u1 Z5 1)⟩,⟨Z879,(R Z4577 u124 124),Z7438,Z879⟩,⟨(R u15 Z1567 15),Z5480,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2412,Z6246,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z172 68),Z3621,Z7077,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R Z5069 u87 87),Z7588,(R u117 Z1069 117)⟩,⟨Z1776,(R Z5685 u126 126),Z1776,Z1776⟩,⟨Z2672,(R Z6517 u110 110),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z3789,Z7193,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5213 u87 87),(R Z7723 u110 110),(R u121 Z1268 121)⟩,⟨Z1995,(R Z5783 u124 124),Z1995,Z1995⟩,⟨(R u64 Z2873 64),Z6734,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z618,(R Z4238 u87 87),Z7301,Z618⟩,⟨(R u32 Z1395 32),(R Z5337 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2194,Z6002,Z2194,Z2194⟩,⟨(R u57 Z3015 57),Z6866,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3462,Z6995,(R u65 Z25 65)⟩,⟨Z908,(R Z4637 u124 124),Z7456,Z908⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5521 u103 103),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u112 Z2487 112),Z6314,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3677,Z7115,(R u65 Z218 65)⟩,⟨Z1115,(R Z5112 u124 124),Z7644,Z1115⟩,⟨(R u4 Z1827 4),(R Z5707 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6550,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z456,Z3833,(R Z7223 u110 110),Z456⟩,⟨Z1310,(R (R Z5259 u87 87) u103 103),Z7751,Z1310⟩,⟨(R u112 Z2067 112),(R Z5812 u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2920 57),Z6757,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4311,Z7350,(R u78 Z692 78)⟩,⟨Z1453,Z5376,Z1453,Z1453⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6898,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,Z7013,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u87 87),(R Z4697 u124 124),(R (R Z7484 u110 110) u116 116),(R Z964 u87 87)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5558,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6386 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3713,Z7137,Z281⟩,⟨Z1146,(R (R Z5146 u103 103) u126 126),Z7673,Z1146⟩,⟨(R u53 Z1879 53),(R (R Z5730 u103 103) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R Z6614 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z535,Z3878,Z7248,Z535⟩,⟨Z1339,(R Z5288 u87 87),(R Z7789 u116 116),Z1339⟩,⟨(R u121 Z2117 121),(R Z5855 u126 126),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2939 121),(R Z6802 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4410 u124 124),(R Z7384 u110 110),(R u15 Z714 15)⟩,⟨Z1498,Z5408,Z1498,Z1498⟩,⟨(R u112 Z2269 112),Z6122,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3255,Z6917,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3574,Z7045,(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R (R Z4721 u124 124) u126 126),(R Z7535 u110 110),(R u68 Z999 68)⟩,⟨Z1738,(R (R Z5661 u103 103) u126 126),Z1738,Z1738⟩,⟨Z2618,Z6458,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z347 4),Z3738,(R (R Z7168 u110 110) u116 116),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),Z5186,Z7699,(R u32 Z1202 32)⟩,⟨Z1944,(R Z5758 u124 124),Z1944,Z1944⟩,⟨(R u117 Z2789 117),(R (R Z6694 u110 110) u116 116),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4172,(R Z7268 u110 110),(R u4 Z566 4)⟩,⟨Z1375,(R Z5316 u103 103),(R (R Z7838 u110 110) u116 116),Z1375⟩,⟨Z2159,Z5914,Z2159,Z2159⟩,⟨(R u57 Z2955 57),(R Z6837 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R Z4506 u126 126),Z7414,Z758⟩,⟨(R u78 Z1543 78),Z5444,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2334,Z6182,Z2334,Z2334⟩,⟨(R u64 (R u32 Z3279 32) 64),(R Z6942 u110 110),(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z6979,(R u1 Z11 1)⟩,⟨Z888,Z4587,(R Z7442 u116 116),Z888⟩,⟨Z1571,Z5494,Z1571,Z1571⟩,⟨(R u15 Z2416 15),Z6262,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u1 Z176 1),Z3637,Z7086,(R u1 Z176 1)⟩,⟨Z1088,Z5074,Z7599,Z1088⟩,⟨Z1789,(R Z5695 u124 124),Z1789,Z1789⟩,⟨Z2679,Z6522,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z404 1),Z3795,Z7197,(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),(R (R Z5220 u87 87) u126 126),(R Z7730 u116 116),(R u121 Z1276 121)⟩,⟨Z2002,(R Z5787 u124 124),Z2002,Z2002⟩,⟨(R u64 Z2879 64),Z6742,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4246 u87 87) u126 126),Z7314,(R u78 Z633 78)⟩,⟨(R u32 Z1407 32),(R Z5361 u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2206,Z6018,Z2206,Z2206⟩,⟨(R u121 Z3039 121),(R Z6872 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3477,(R Z6999 u116 116),(R u65 Z29 65)⟩,⟨Z915,(R Z4644 u126 126),Z7461,Z915⟩,⟨(R u32 Z1614 32),Z5531,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6330,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨Z244,Z3684,Z7120,Z244⟩,⟨Z1119,Z5128,(R Z7648 u110 110),Z1119⟩,⟨(R u4 Z1834 4),(R (R Z5714 u103 103) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6558,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3840,Z7233,(R Z466 u14 14)⟩,⟨Z1317,(R (R Z5264 u87 87) u103 103),(R Z7757 u116 116),Z1317⟩,⟨Z2072,(R Z5825 u124 124),Z2072,Z2072⟩,⟨(R u57 Z2926 57),(R Z6762 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4340,Z7356,(R (R u78 Z701 78) u110 110)⟩,⟨Z1470,(R Z5380 u126 126),Z1470,Z1470⟩,⟨Z2238,Z6070,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6904,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3536,(R Z7023 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),(R Z4704 u126 126),(R Z7499 u116 116),(R Z969 u87 87)⟩,⟨(R u65 Z1692 65),(R Z5574 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6409,Z2576,Z2576⟩⟩,⟨⟨Z304,Z3721,(R Z7141 u110 110),Z304⟩,⟨Z1153,(R Z5155 u126 126),(R (R Z7683 u110 110) u116 116),Z1153⟩,⟨(R u117 Z1907 117),(R (R Z5741 u103 103) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),Z6634,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3883,(R Z7253 u110 110),(R Z544 u79 79)⟩,⟨Z1347,(R (R Z5301 u87 87) u126 126),Z7800,Z1347⟩,⟨(R u121 Z2125 121),(R (R Z5860 u124 124) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6821,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4419,(R Z7392 u110 110),(R u15 Z718 15)⟩,⟨(R u32 Z1502 32),(R Z5412 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2279 112),Z6133,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3259 u128 128),Z6923,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3579,(R Z7051 u116 116),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4725 u124 124),(R Z7555 u116 116),(R u68 Z1010 68)⟩,⟨Z1746,Z5667,Z1746,Z1746⟩,⟨Z2634,Z6474,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z361 68),Z3746,Z7178,(R u68 Z361 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5190 u124 124) u126 126),(R Z7703 u116 116),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1962,(R Z5765 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2810 53),Z6715,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4180 u124 124),Z7280,(R u68 Z581 68)⟩,⟨Z1379,Z5322,(R Z7846 u116 116),Z1379⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R u121 Z2982 121),(R Z6844 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4524 u103 103),Z7423,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1555 32),(R Z5455 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2345 u110 110),Z6194,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z6985,(R u1 Z15 1)⟩,⟨Z892,Z4606,Z7447,Z892⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5501 u126 126),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u15 Z2420 15),(R Z6278 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z186 1),Z3644,Z7095,(R u1 Z186 1)⟩,⟨Z1100,Z5080,(R (R Z7628 u110 110) u116 116),Z1100⟩,⟨(R Z1813 u103 103),(R Z5699 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z6534,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z422 65),Z3801,Z7204,(R u65 Z422 65)⟩,⟨Z1282,(R Z5231 u87 87),(R Z7737 u110 110),Z1282⟩,⟨Z2033,(R Z5794 u126 126),Z2033,Z2033⟩,⟨(R (R Z2907 u116 116) u128 128),Z6749,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4276,Z7337,(R u78 Z679 78)⟩,⟨(R Z1441 u96 96),(R Z5367 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨Z3060,Z6885,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7004,(R u65 Z33 65)⟩,⟨Z928,Z4680,Z7468,Z928⟩,⟨(R u32 Z1618 32),(R (R Z5539 u103 103) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2507,Z6350,Z2507,Z2507⟩⟩,⟨⟨(R Z253 u14 14),Z3690,(R Z7126 u116 116),(R Z253 u14 14)⟩,⟨Z1124,Z5134,(R Z7656 u110 110),Z1124⟩,⟨(R u68 Z1848 68),(R Z5720 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6578,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3861,Z7238,(R u78 Z479 78)⟩,⟨Z1326,(R (R Z5274 u87 87) u124 124),(R Z7763 u110 110),Z1326⟩,⟨Z2083,(R Z5830 u126 126),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z6781,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4362 u126 126),Z7363,(R u15 Z706 15)⟩,⟨Z1474,(R Z5394 u124 124),Z1474,Z1474⟩,⟨Z2242,(R Z6086 u110 110),Z2242,Z2242⟩,⟨(R u64 Z3172 64),Z6908,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,(R (R Z7032 u110 110) u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z4710 u124 124),Z7512,(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),(R Z5581 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z6422,Z2605,Z2605⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3726,(R Z7156 u116 116),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u32 Z1184 32),(R Z5163 u126 126),Z7690,(R u32 Z1184 32)⟩,⟨Z1924,(R (R Z5747 u103 103) u124 124),Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z6654,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3962 u124 124),Z7258,(R u4 Z551 4)⟩,⟨Z1364,(R (R Z5307 u87 87) u124 124),(R Z7806 u116 116),Z1364⟩,⟨Z2136,(R Z5864 u126 126),Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z6827 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4484,Z7399,(R u15 Z722 15)⟩,⟨Z1509,(R Z5417 u126 126),Z1509,Z1509⟩,⟨Z2296,Z6146,Z2296,Z2296⟩,⟨(R u64 Z3265 64),Z6929,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,Z7063,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4730 u126 126),Z7572,(R u53 Z1032 53)⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6494,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R Z7184 u110 110),(R u68 Z371 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5198 u87 87),(R Z7710 u116 116),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1973,Z5775,Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z6720,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4187,(R Z7287 u110 110),(R u68 Z589 68)⟩,⟨Z1387,Z5326,Z1387,Z1387⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨(R u57 Z3001 57),Z6853,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4541 u103 103) u124 124),Z7427,(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5462 u103 103) u126 126),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2354,Z6210,Z2354,Z2354⟩,⟨Z3339,Z6960,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z6989,(R u65 Z21 65)⟩,⟨Z899,(R Z4613 u126 126),(R Z7451 u116 116),Z899⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5505,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2433 112),Z6302,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3651,Z7111,(R u65 Z208 65)⟩,⟨Z1108,(R Z5099 u124 124),Z7637,Z1108⟩,⟨(R Z1817 u103 103),(R Z5703 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2723 53),Z6542,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3808,Z7216,(R u65 Z430 65)⟩,⟨Z1300,(R Z5254 u87 87),(R Z7744 u110 110),Z1300⟩,⟨(R Z2052 u48 48),(R Z5805 u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2911 u116 116) u128 128),Z6753,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4304 u124 124),Z7344,(R u78 Z684 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5371 u103 103) u126 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2221,Z6050,Z2221,Z2221⟩,⟨(R u64 Z3071 64),Z6893,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,Z7009,(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,(R Z4686 u126 126),(R Z7477 u116 116),Z942⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5550,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6370,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3696,Z7132,(R u78 Z268 78)⟩,⟨Z1128,(R Z5142 u103 103),(R Z7665 u116 116),Z1128⟩,⟨(R u68 Z1859 68),(R Z5724 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3874,Z7243,(R u15 Z500 15)⟩,⟨Z1335,(R Z5281 u87 87),(R Z7778 u110 110),Z1335⟩,⟨(R u57 Z2100 57),(R Z5836 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),Z6787,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4388,(R Z7368 u116 116),(R u15 Z710 15)⟩,⟨Z1487,Z5404,Z1487,Z1487⟩,⟨(R Z2264 u48 48),Z6106,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3211,Z6912,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3563,Z7041,(R u4 Z149 4)⟩,⟨(R u4 Z986 4),(R Z4714 u126 126),(R Z7520 u116 116),(R u4 Z986 4)⟩,⟨Z1729,(R Z5585 u124 124),Z1729,Z1729⟩,⟨(R Z2609 u116 116),(R Z6442 u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R Z7161 u116 116),(R u4 Z340 4)⟩,⟨Z1195,Z5179,Z7694,Z1195⟩,⟨Z1938,(R (R Z5752 u103 103) u126 126),Z1938,Z1938⟩,⟨(R u117 Z2782 117),(R Z6674 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4144,Z7262,(R u4 Z560 4)⟩,⟨Z1370,(R (R Z5311 u87 87) u124 124),(R Z7823 u110 110),Z1370⟩,⟨Z2149,(R (R Z5869 u124 124) u126 126),Z2149,Z2149⟩,⟨(R u57 Z2951 57),Z6833,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4501 u124 124),(R Z7407 u110 110),(R u15 Z728 15)⟩,⟨Z1518,Z5423,Z1518,Z1518⟩,⟨Z2318,(R Z6164 u116 116),Z2318,Z2318⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6937,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,Z7070,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z5061 u87 87),Z7579,(R u117 Z1056 117)⟩,⟨Z1763,(R Z5678 u126 126),Z1763,Z1763⟩,⟨Z2667,Z6503,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z378 68),Z3782,Z7189,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5207 u87 87),Z7715,(R u57 Z1242 57)⟩,⟨Z1982,Z5779,Z1982,Z1982⟩,⟨(R u117 Z2834 117),(R Z6727 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z599,(R (R Z4212 u87 87) u103 103),Z7296,Z599⟩,⟨Z1391,Z5331,Z1391,Z1391⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨(R u57 Z3011 57),(R Z6859 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,(R (R Z4548 u103 103) u126 126),Z7431,Z864⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5473,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6226 u116 116),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3353,Z6968,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z6976,(R u1 Z7 1)⟩,⟨Z882,(R Z4580 u124 124),Z7439,Z882⟩,⟨Z1568,Z5483,Z1568,Z1568⟩,⟨Z2413,Z6250,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z173 68),Z3632,(R Z7078 u110 110),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z5070 u87 87) u124 124),Z7594,Z1076⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨Z2673,(R Z6518 u110 110),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z392 1),Z3791,Z7194,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5214 u87 87),Z7724,(R u121 Z1270 121)⟩,⟨Z1998,(R Z5784 u126 126),Z1998,Z1998⟩,⟨(R u64 Z2876 64),Z6736,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z619,(R (R Z4241 u87 87) u124 124),(R Z7303 u110 110),Z619⟩,⟨Z1398,(R Z5338 u126 126),Z1398,Z1398⟩,⟨Z2195,Z6006,Z2195,Z2195⟩,⟨(R u121 Z3036 121),(R Z6867 u116 116),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,Z6996,(R u65 Z26 65)⟩,⟨Z911,(R Z4638 u124 124),(R Z7457 u110 110),Z911⟩,⟨(R u32 Z1611 32),Z5524,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2489 112),Z6318,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3680,(R Z7116 u116 116),(R u65 Z219 65)⟩,⟨Z1116,(R Z5113 u126 126),Z7645,Z1116⟩,⟨(R u4 Z1828 4),(R Z5709 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z6553 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3835,Z7227,(R Z461 u14 14)⟩,⟨Z1311,(R (R Z5260 u87 87) u103 103),Z7754,Z1311⟩,⟨Z2068,(R (R Z5814 u124 124) u126 126),Z2068,Z2068⟩,⟨(R u57 Z2921 57),Z6758,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4312,(R Z7351 u116 116),(R u78 Z695 78)⟩,⟨Z1455,Z5377,Z1455,Z1455⟩,⟨Z2233,Z6065,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6901,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3528,(R Z7014 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),(R Z4698 u124 124),(R Z7486 u116 116),(R Z966 u87 87)⟩,⟨(R u1 Z1663 1),Z5562,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6394 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u15 Z289 15),Z3716,Z7138,(R u15 Z289 15)⟩,⟨Z1147,(R Z5147 u103 103),(R Z7674 u110 110),Z1147⟩,⟨(R u53 Z1885 53),(R Z5731 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z6618,Z2753,Z2753⟩⟩,⟨⟨(R Z540 u79 79),Z3879,Z7250,(R Z540 u79 79)⟩,⟨Z1340,(R (R Z5289 u87 87) u124 124),(R Z7791 u110 110),Z1340⟩,⟨(R u121 Z2119 121),Z5856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),Z6803,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4414 u126 126),Z7385,(R u15 Z715 15)⟩,⟨Z1499,(R Z5409 u124 124),Z1499,Z1499⟩,⟨Z2272,Z6126,Z2272,Z2272⟩,⟨Z3256,Z6920,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3575,Z7047,(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R (R Z4722 u124 124) u126 126),Z7549,(R u68 Z1002 68)⟩,⟨Z1741,(R Z5662 u103 103),Z1741,Z1741⟩,⟨Z2620,Z6462,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z7173,(R u4 Z351 4)⟩,⟨Z1205,(R Z5187 u124 124),Z7700,Z1205⟩,⟨Z1945,(R Z5759 u126 126),Z1945,Z1945⟩,⟨(R Z2805 u126 126),(R Z6702 u116 116),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R Z7274 u110 110),(R u68 Z574 68)⟩,⟨Z1376,Z5317,(R Z7840 u116 116),Z1376⟩,⟨Z2161,(R Z5947 u116 116),Z2161,Z2161⟩,⟨(R u57 Z2956 57),Z6839,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4507 u126 126),Z7417,(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z5451 u124 124),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2336,Z6186,Z2336,Z2336⟩,⟨(R u64 (R u32 Z3282 32) 64),Z6943,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,(R Z6980 u116 116),(R u1 Z12 1)⟩,⟨Z889,Z4588,Z7444,Z889⟩,⟨(R u15 Z1572 15),(R Z5496 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2417 15),Z6266,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3639,Z7089,(R u1 Z180 1)⟩,⟨Z1090,Z5076,Z7600,Z1090⟩,⟨Z1790,(R Z5696 u126 126),Z1790,Z1790⟩,⟨Z2683,(R Z6526 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),Z3797,(R Z7198 u110 110),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5221 u87 87),Z7733,(R u121 Z1277 121)⟩,⟨Z2003,(R Z5788 u126 126),Z2003,Z2003⟩,⟨Z2895,(R Z6744 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4248 u87 87) u126 126),(R Z7318 u116 116),(R u78 Z634 78)⟩,⟨Z1418,Z5362,Z1418,Z1418⟩,⟨Z2207,(R Z6022 u116 116),Z2207,Z2207⟩,⟨(R u121 Z3040 121),(R Z6876 u116 116),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3483,Z7001,(R u65 Z30 65)⟩,⟨Z916,Z4648,Z7462,Z916⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5534 u103 103),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),(R Z6334 u110 110),(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3686,Z7122,(R Z249 u14 14)⟩,⟨Z1120,Z5129,(R Z7650 u116 116),Z1120⟩,⟨(R u4 Z1836 4),(R (R Z5715 u103 103) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z6561 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3841,(R Z7234 u110 110),(R u78 Z472 78)⟩,⟨Z1320,(R (R (R Z5265 u87 87) u103 103) u124 124),(R Z7759 u110 110),Z1320⟩,⟨(R u112 Z2073 112),(R Z5826 u126 126),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2927 57),Z6771,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4352,(R Z7358 u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1471,Z5381,Z1471,Z1471⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6905,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3538,(R Z7025 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4706,Z7501,Z970⟩,⟨(R u65 Z1694 65),(R Z5575 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6410,Z2581,Z2581⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3722,(R Z7148 u110 110),(R (R Z328 u79 79) u87 87)⟩,⟨Z1154,Z5156,(R Z7685 u116 116),Z1154⟩,⟨(R u117 Z1914 117),(R Z5743 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z6638 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3884,Z7254,(R Z545 u79 79)⟩,⟨Z1349,(R Z5303 u87 87),(R Z7801 u116 116),Z1349⟩,⟨(R u121 Z2126 121),(R Z5861 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z6823,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4420,(R (R Z7393 u110 110) u116 116),(R u15 Z719 15)⟩,⟨(R u32 Z1504 32),(R Z5413 u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2281 112),Z6134,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3260 u128 128),Z6924,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3581,Z7053,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4726 u124 124),(R Z7561 u110 110),(R u68 Z1013 68)⟩,⟨Z1749,Z5668,Z1749,Z1749⟩,⟨Z2635,Z6481,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z365 68),Z3749,Z7179,(R u68 Z365 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5191 u124 124),Z7706,(R (R Z1230 u87 87) u96 96)⟩,⟨Z1963,(R Z5766 u126 126),Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z6716,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4182 u126 126),(R Z7281 u116 116),(R u68 Z583 68)⟩,⟨Z1381,Z5323,(R (R Z7849 u110 110) u116 116),Z1381⟩,⟨Z2176,Z5966,Z2176,Z2176⟩,⟨(R (R Z2998 u124 124) u126 126),Z6845,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4536 u103 103),Z7424,(R u1 Z814 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5456 u103 103),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2346 u110 110),Z6197,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3323,(R Z6955 u110 110),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,Z6986,(R u1 Z16 1)⟩,⟨Z894,Z4608,Z7448,Z894⟩,⟨(R (R Z1601 u87 87) u96 96),Z5502,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u15 Z2421 15),(R Z6286 u116 116),(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z202 65),Z3645,(R Z7105 u116 116),(R u65 Z202 65)⟩,⟨Z1104,(R Z5085 u124 124),Z7633,Z1104⟩,⟨(R Z1814 u103 103),(R Z5700 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2691,Z6537,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z424 65),Z3803,Z7205,(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5232 u87 87) u124 124),Z7738,Z1288⟩,⟨Z2034,Z5795,Z2034,Z2034⟩,⟨(R Z2908 u116 116),Z6750,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z680 78),Z4298,(R Z7339 u110 110),(R u78 Z680 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5368 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2216,Z6038,Z2216,Z2216⟩,⟨(R u64 Z3065 64),Z6886,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7005 u110 110),(R u65 Z34 65)⟩,⟨Z935,(R Z4681 u124 124),Z7469,Z935⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5540 u103 103) u126 126),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3691,Z7128,(R Z254 u14 14)⟩,⟨Z1125,(R Z5135 u124 124),Z7657,Z1125⟩,⟨(R u68 Z1851 68),(R Z5721 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6582,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3866,Z7239,(R u78 Z485 78)⟩,⟨Z1328,(R (R Z5275 u87 87) u126 126),(R Z7766 u116 116),Z1328⟩,⟨(R u57 Z2086 57),(R Z5832 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z6782,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4364 u126 126),Z7364,(R u15 Z707 15)⟩,⟨Z1476,(R Z5395 u126 126),Z1476,Z1476⟩,⟨Z2244,Z6090,Z2244,Z2244⟩,⟨(R u64 Z3173 64),Z6909,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R Z7034 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z4711 u124 124),Z7513,(R u4 Z980 4)⟩,⟨Z1706,(R Z5582 u126 126),Z1706,Z1706⟩,⟨Z2606,Z6426,Z2606,Z2606⟩⟩,⟨⟨Z334,Z3727,Z7158,Z334⟩,⟨Z1186,Z5168,Z7691,Z1186⟩,⟨Z1929,(R (R Z5748 u103 103) u126 126),Z1929,Z1929⟩,⟨(R u53 Z2762 53),(R Z6658 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4124 u87 87),Z7259,(R u4 Z554 4)⟩,⟨Z1366,(R (R Z5308 u87 87) u126 126),(R Z7812 u110 110),Z1366⟩,⟨Z2137,(R (R Z5866 u124 124) u126 126),Z2137,Z2137⟩,⟨(R u57 Z2948 57),Z6829,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4492,Z7400,(R u15 Z723 15)⟩,⟨(R u32 Z1511 32),Z5419,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2299,Z6150,Z2299,Z2299⟩,⟨(R u64 Z3266 64),Z6934,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,(R Z7064 u110 110),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4731 u126 126),(R Z7574 u110 110),(R u53 Z1038 53)⟩,⟨Z1760,Z5675,Z1760,Z1760⟩,⟨(R Z2661 u116 116),Z6497,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3776,Z7185,(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R Z5204 u87 87),Z7712,(R Z1234 u96 96)⟩,⟨(R Z1974 u110 110),(R Z5776 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2821 53),Z6722,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,(R (R Z7288 u110 110) u116 116),(R u68 Z590 68)⟩,⟨Z1388,Z5328,Z1388,Z1388⟩,⟨(R Z2183 u110 110),Z5982,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3002 57),Z6856,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4542 u103 103) u124 124),Z7428,(R u65 Z845 65)⟩,⟨(R u32 Z1560 32),(R Z5470 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨Z3341,Z6962,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R Z6990 u116 116),(R u65 Z22 65)⟩,⟨Z901,(R Z4616 u126 126),Z7453,Z901⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5506 u124 124) u126 126),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2439,Z6306,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z212 65),Z3671,Z7112,(R u65 Z212 65)⟩,⟨Z1110,(R Z5100 u126 126),(R Z7639 u110 110),Z1110⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z6545,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3809,Z7217,(R u65 Z431 65)⟩,⟨Z1302,(R (R Z5255 u87 87) u124 124),Z7745,Z1302⟩,⟨Z2053,(R Z5808 u124 124),Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z6754,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4306 u126 126),Z7347,(R u78 Z686 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5372 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2222,Z6054,Z2222,Z2222⟩,⟨Z3072,Z6895,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,Z7010,(R u4 (R u1 Z39 1) 4)⟩,⟨Z945,(R Z4688 u126 126),(R Z7479 u110 110),Z945⟩,⟨(R u32 Z1623 32),Z5555,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6374,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3707,(R Z7133 u110 110),(R u78 Z269 78)⟩,⟨Z1134,(R Z5143 u103 103),Z7667,Z1134⟩,⟨(R u68 Z1862 68),(R Z5727 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z6605,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3875,(R Z7244 u110 110),(R u15 Z512 15)⟩,⟨Z1336,(R (R Z5282 u87 87) u124 124),(R Z7783 u110 110),Z1336⟩,⟨(R u57 Z2102 57),(R Z5837 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),(R Z6789 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4392,Z7371,(R u15 Z711 15)⟩,⟨Z1495,(R Z5405 u124 124),Z1495,Z1495⟩,⟨Z2266,Z6110,Z2266,Z2266⟩,⟨(R u64 Z3221 64),(R Z6913 u110 110),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,Z7042,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z4715 u126 126),Z7522,(R u4 Z987 4)⟩,⟨Z1734,(R Z5586 u126 126),Z1734,Z1734⟩,⟨(R Z2610 u116 116),Z6450,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3733,(R Z7163 u110 110),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z5180 u124 124),(R Z7695 u116 116),(R u32 Z1197 32)⟩,⟨Z1939,Z5753,Z1939,Z1939⟩,⟨(R u117 Z2783 117),Z6678,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4148 u103 103),(R Z7263 u116 116),(R u4 Z561 4)⟩,⟨Z1372,(R (R Z5312 u87 87) u126 126),(R Z7827 u110 110),Z1372⟩,⟨Z2151,(R Z5870 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z6834,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4502 u124 124),(R Z7409 u116 116),(R u15 Z729 15)⟩,⟨Z1531,(R Z5428 u124 124),Z1531,Z1531⟩,⟨Z2319,Z6170,Z2319,Z2319⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6938,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,Z7071,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z5063 u87 87),Z7580,(R u117 Z1058 117)⟩,⟨Z1764,Z5681,Z1764,Z1764⟩,⟨Z2668,Z6506,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z379 68),Z3783,Z7190,(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5208 u87 87),(R Z7719 u110 110),(R u57 Z1248 57)⟩,⟨Z1984,(R Z5780 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6728,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4220 u87 87),Z7297,(R u15 Z612 15)⟩,⟨Z1392,Z5332,Z1392,Z1392⟩,⟨(R Z2187 u110 110),Z5994,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3012 57),Z6860,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z873,Z4556,(R Z7432 u116 116),Z873⟩,⟨Z1564,Z5477,Z1564,Z1564⟩,⟨(R (R Z2372 u14 14) u48 48),Z6234,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3355,Z6971,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z6977,(R u1 Z8 1)⟩,⟨Z885,(R Z4582 u126 126),(R Z7440 u110 110),Z885⟩,⟨(R u15 Z1569 15),(R Z5485 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2414 15),Z6253,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3633,(R Z7080 u116 116),(R u68 Z174 68)⟩,⟨Z1082,(R (R Z5071 u87 87) u126 126),(R Z7595 u116 116),Z1082⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨Z2677,(R Z6519 u110 110),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z396 1),Z3793,Z7195,(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5217 u87 87),(R Z7727 u110 110),(R u121 Z1271 121)⟩,⟨Z2000,Z5785,Z2000,Z2000⟩,⟨(R u64 Z2877 64),Z6737,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4242 u87 87) u124 124),Z7304,(R u78 Z631 78)⟩,⟨(R u32 Z1401 32),Z5339,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2196,Z6010,Z2196,Z2196⟩,⟨(R u121 Z3037 121),Z6869,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R Z6997 u110 110),(R u65 Z27 65)⟩,⟨Z913,(R Z4640 u124 124),Z7458,Z913⟩,⟨(R u32 Z1612 32),(R Z5529 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2498 112),Z6322,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z225,Z3682,Z7118,Z225⟩,⟨Z1117,Z5114,Z7646,Z1117⟩,⟨(R u4 Z1831 4),(R Z5712 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z6554 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3837,Z7229,(R Z462 u14 14)⟩,⟨Z1313,(R (R Z5262 u87 87) u103 103),(R Z7755 u110 110),Z1313⟩,⟨(R u112 Z2070 112),(R Z5815 u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2922 57),(R Z6760 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4324,Z7353,(R u78 Z699 78)⟩,⟨Z1458,Z5378,Z1458,Z1458⟩,⟨Z2236,Z6066,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6902,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7018 u110 110),Z88⟩,⟨Z967,(R Z4700 u124 124),Z7490,Z967⟩,⟨Z1680,(R Z5563 u124 124),Z1680,Z1680⟩,⟨Z2572,Z6402,Z2572,Z2572⟩⟩,⟨⟨(R u15 Z290 15),Z3718,Z7139,(R u15 Z290 15)⟩,⟨Z1150,Z5153,Z7675,Z1150⟩,⟨(R u117 Z1903 117),(R Z5738 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R Z6622 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3881,Z7251,(R Z541 u79 79)⟩,⟨Z1341,(R (R Z5290 u87 87) u126 126),Z7797,Z1341⟩,⟨(R u121 Z2121 121),(R Z5857 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),(R Z6804 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4416 u126 126),(R Z7386 u116 116),(R u15 Z716 15)⟩,⟨Z1500,(R Z5410 u126 126),Z1500,Z1500⟩,⟨(R u112 Z2273 112),Z6129,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3257,Z6921,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,Z7048,(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R (R Z4723 u124 124) u126 126),(R Z7553 u110 110),(R u68 Z1004 68)⟩,⟨Z1743,Z5663,Z1743,Z1743⟩,⟨Z2621,Z6466,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z7176,(R u4 Z352 4)⟩,⟨Z1221,(R Z5188 u126 126),(R Z7701 u110 110),Z1221⟩,⟨Z1947,Z5763,Z1947,Z1947⟩,⟨Z2806,Z6713,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z577 68),(R Z4177 u124 124),Z7275,(R u68 Z577 68)⟩,⟨Z1377,Z5318,(R Z7843 u110 110),Z1377⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨(R u121 Z2980 121),Z6840,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4512,Z7420,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1553,(R Z5452 u126 126),Z1553,Z1553⟩,⟨(R Z2342 u110 110),Z6189,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3317,(R Z6944 u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z6982,(R u1 Z13 1)⟩,⟨Z890,Z4600,Z7445,Z890⟩,⟨(R u15 Z1573 15),(R Z5497 u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2418,Z6270,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z181 1),Z3641,(R Z7091 u110 110),(R u1 Z181 1)⟩,⟨Z1093,(R Z5077 u103 103),(R Z7601 u110 110),Z1093⟩,⟨Z1791,Z5697,Z1791,Z1791⟩,⟨Z2684,(R Z6528 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),Z3799,Z7199,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5224 u87 87) u103 103),Z7735,(R u121 Z1279 121)⟩,⟨Z2030,Z5792,Z2030,Z2030⟩,⟨Z2901,Z6745,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z635 78),(R Z4252 u87 87),Z7332,(R u78 Z635 78)⟩,⟨Z1422,(R Z5363 u103 103),Z1422,Z1422⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R u121 Z3041 121),(R Z6878 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7002,(R u65 Z31 65)⟩,⟨Z917,Z4676,(R Z7464 u110 110),Z917⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5536 u103 103),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6338,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3688,Z7123,(R Z250 u14 14)⟩,⟨Z1121,Z5130,Z7654,Z1121⟩,⟨(R u4 Z1837 4),(R Z5716 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6562 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3854,Z7235,(R u78 Z473 78)⟩,⟨Z1322,(R (R (R Z5266 u87 87) u103 103) u126 126),Z7760,Z1322⟩,⟨(R u112 Z2076 112),Z5828,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2928 57),(R Z6775 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4358 u124 124),Z7359,(R (R u78 Z703 78) u110 110)⟩,⟨Z1472,(R Z5387 u124 124),Z1472,Z1472⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨(R u64 Z3170 64),Z6906,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,(R Z7027 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4708,(R Z7508 u110 110),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R Z5578 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6414,Z2582,Z2582⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3724,(R Z7150 u116 116),(R (R Z329 u79 79) u103 103)⟩,⟨Z1155,Z5161,Z7688,Z1155⟩,⟨(R u117 Z1917 117),(R (R Z5744 u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z6642,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z3885,(R Z7255 u116 116),Z546⟩,⟨Z1358,(R (R Z5304 u87 87) u124 124),Z7803,Z1358⟩,⟨(R u121 Z2128 121),(R Z5862 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z6824,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4472 u103 103),(R Z7395 u116 116),(R u15 Z720 15)⟩,⟨Z1505,(R (R Z5415 u124 124) u126 126),Z1505,Z1505⟩,⟨(R Z2292 u124 124),Z6138,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3261 u128 128),Z6926,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,Z7060,(R u68 Z162 68)⟩,⟨Z1023,(R Z4728 u124 124),(R (R Z7562 u110 110) u116 116),Z1023⟩,⟨Z1750,(R Z5669 u124 124),Z1750,Z1750⟩,⟨Z2639,(R Z6486 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z366 68),Z3756,Z7180,(R u68 Z366 68)⟩,⟨(R Z1231 u87 87),(R Z5192 u126 126),Z7707,(R Z1231 u87 87)⟩,⟨(R Z1971 u110 110),Z5767,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),Z6717,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4185,(R Z7283 u110 110),(R u68 Z586 68)⟩,⟨Z1384,(R Z5324 u124 124),Z1384,Z1384⟩,⟨Z2177,Z5970,Z2177,Z2177⟩,⟨Z2999,(R Z6846 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z817 1),(R Z4538 u103 103),Z7425,(R u1 Z817 1)⟩,⟨(R u32 Z1557 32),(R Z5460 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2347,Z6202,Z2347,Z2347⟩,⟨Z3331,Z6956,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z6987,(R u1 Z18 1)⟩,⟨Z895,(R Z4609 u124 124),(R Z7449 u110 110),Z895⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5503 u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u112 Z2428 112),Z6294,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3647,Z7107,(R u65 Z206 65)⟩,⟨Z1105,(R Z5086 u126 126),Z7634,Z1105⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2692,Z6538,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z427 65),Z3805,(R Z7211 u110 110),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5233 u87 87) u126 126),Z7742,Z1296⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R Z2909 u128 128),Z6751,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4301 u124 124),(R Z7341 u116 116),(R u78 Z681 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5369 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2219,Z6042,Z2219,Z2219⟩,⟨(R u64 Z3069 64),Z6889,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7006,(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R Z4682 u124 124),(R Z7472 u116 116),Z938⟩,⟨(R u32 Z1620 32),(R Z5548 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6361,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3692,Z7129,(R u78 Z262 78)⟩,⟨Z1126,(R Z5136 u126 126),Z7661,Z1126⟩,⟨(R u68 Z1853 68),(R (R Z5722 u103 103) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z6585 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z490,Z3868,Z7241,Z490⟩,⟨Z1329,(R Z5276 u87 87),Z7771,Z1329⟩,⟨(R u57 Z2089 57),(R Z5833 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),Z6783,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4368,(R Z7366 u110 110),(R u15 Z708 15)⟩,⟨Z1479,Z5396,Z1479,Z1479⟩,⟨Z2245,(R Z6094 u116 116),Z2245,Z2245⟩,⟨(R u64 Z3174 64),Z6910,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,Z7037,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z4712 u124 124),Z7516,(R u4 Z982 4)⟩,⟨Z1712,Z5583,Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z6430,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3729,(R Z7159 u110 110),(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),(R Z5169 u124 124),Z7692,(R u32 Z1187 32)⟩,⟨Z1935,(R (R (R Z5750 u103 103) u124 124) u126 126),Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z6662,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4126,Z7260,(R u4 Z555 4)⟩,⟨Z1367,(R Z5309 u87 87),(R Z7819 u110 110),Z1367⟩,⟨Z2147,(R Z5867 u124 124),Z2147,Z2147⟩,⟨(R u57 Z2949 57),Z6830,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4496,Z7401,(R u15 Z724 15)⟩,⟨(R u32 Z1513 32),(R Z5420 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2308,(R Z6154 u110 110),Z2308,Z2308⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6935,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,Z7065,(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),(R Z4732 u126 126),(R Z7576 u116 116),(R u53 Z1041 53)⟩,⟨Z1761,Z5676,Z1761,Z1761⟩,⟨(R Z2663 u116 116),Z6498,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z373 68),Z3778,(R Z7186 u116 116),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5205 u87 87) u124 124),Z7713,Z1235⟩,⟨(R Z1975 u110 110),(R Z5777 u126 126),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2822 53),Z6724,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4200 u87 87),(R Z7290 u116 116),(R u68 Z592 68)⟩,⟨Z1389,(R Z5329 u103 103),Z1389,Z1389⟩,⟨(R Z2184 u110 110),Z5986,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3003 57),Z6857,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4544 u103 103) u124 124),Z7429,(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5471 u126 126),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2365,(R Z6218 u110 110),Z2365,Z2365⟩,⟨Z3351,Z6964,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z6992,(R u65 Z23 65)⟩,⟨Z903,Z4632,Z7454,Z903⟩,⟨(R u32 Z1608 32),(R Z5507 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6309,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3674,Z7113,(R u65 Z213 65)⟩,⟨Z1113,(R Z5104 u103 103),Z7640,Z1113⟩,⟨(R u4 Z1822 4),(R (R Z5705 u124 124) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6546,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3823,Z7218,Z436⟩,⟨Z1305,(R (R Z5256 u87 87) u126 126),(R Z7746 u116 116),Z1305⟩,⟨(R Z2055 u48 48),(R Z5809 u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2917 57),Z6755,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4308 u126 126),Z7348,(R u78 Z689 78)⟩,⟨Z1447,Z5373,Z1447,Z1447⟩,⟨Z2224,Z6058,Z2224,Z2224⟩,⟨Z3076,Z6896,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,Z7011,(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,Z4694,(R Z7481 u116 116),Z952⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5556 u124 124),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3710,Z7134,(R u78 Z274 78)⟩,⟨Z1135,(R Z5144 u103 103),Z7670,Z1135⟩,⟨Z1871,(R Z5728 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6606,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,Z3876,Z7245,Z517⟩,⟨Z1337,(R (R Z5283 u87 87) u126 126),(R Z7785 u116 116),Z1337⟩,⟨(R u121 Z2112 121),Z5853,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),(R Z6791 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4406,Z7372,(R u15 Z712 15)⟩,⟨Z1496,(R Z5406 u126 126),Z1496,Z1496⟩,⟨(R Z2267 u48 48),Z6114,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3237,Z6914,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,Z7043,(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4716 u126 126),Z7525,(R u4 Z989 4)⟩,⟨Z1735,(R Z5659 u103 103),Z1735,Z1735⟩,⟨Z2611,Z6453,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3735,(R Z7165 u116 116),(R u4 Z345 4)⟩,⟨Z1198,(R Z5181 u126 126),Z7697,Z1198⟩,⟨Z1942,Z5755,Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R Z6682 u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4156,Z7266,(R u4 Z563 4)⟩,⟨Z1373,Z5313,(R Z7830 u116 116),Z1373⟩,⟨Z2154,(R Z5871 u126 126),Z2154,Z2154⟩,⟨(R u57 Z2953 57),(R Z6835 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4504 u124 124),Z7411,(R u15 Z730 15)⟩,⟨(R u78 Z1532 78),(R Z5429 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2320,Z6174,Z2320,Z2320⟩,⟨(R u64 Z3275 64),Z6940,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,Z7072,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z5064 u87 87),(R Z7584 u110 110),(R u117 Z1059 117)⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨Z2670,Z6510,Z2670,Z2670⟩⟩,⟨⟨Z384,Z3786,Z7191,Z384⟩,⟨(R u57 Z1250 57),(R Z5210 u87 87),Z7720,(R u57 Z1250 57)⟩,⟨Z1985,(R Z5781 u126 126),Z1985,Z1985⟩,⟨Z2859,(R Z6729 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z614 15),(R Z4224 u87 87),Z7298,(R u15 Z614 15)⟩,⟨Z1393,Z5334,Z1393,Z1393⟩,⟨(R Z2188 u110 110),Z5997,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3013 57),(R Z6861 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z875,Z4568,Z7434,Z875⟩,⟨(R u15 Z1565 15),(R Z5478 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6238,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3357,Z6972,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z6978 u110 110),(R u1 Z9 1)⟩,⟨Z887,Z4585,Z7441,Z887⟩,⟨(R u15 Z1570 15),(R Z5486 u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2415,Z6254,Z2415,Z2415⟩⟩,⟨⟨Z175,Z3635,Z7083,Z175⟩,⟨Z1087,(R Z5072 u87 87),Z7598,Z1087⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨Z2678,Z6521,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z3794,Z7196,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5219 u87 87) u124 124),(R (R Z7728 u110 110) u116 116),(R u121 Z1274 121)⟩,⟨Z2001,(R (R Z5786 u124 124) u126 126),Z2001,Z2001⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4244 u87 87) u124 124),(R Z7305 u116 116),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),(R Z5360 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2198,(R Z6014 u110 110),Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z6871,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z6998,(R u65 Z28 65)⟩,⟨Z914,(R Z4642 u126 126),(R Z7459 u116 116),Z914⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5530 u126 126),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6326,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨Z228,Z3683,Z7119,Z228⟩,⟨Z1118,(R Z5127 u103 103),Z7647,Z1118⟩,⟨(R u4 Z1833 4),(R Z5713 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6557,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3839,Z7232,(R Z465 u14 14)⟩,⟨Z1315,(R (R Z5263 u87 87) u103 103),Z7756,Z1315⟩,⟨(R u112 Z2071 112),(R Z5816 u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2924 57),Z6761,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4336,Z7355,(R (R u78 Z700 78) u110 110)⟩,⟨Z1469,(R Z5379 u124 124),Z1469,Z1469⟩,⟨Z2237,Z6069,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6903,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,Z7019,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),(R Z4701 u126 126),Z7495,(R Z968 u87 87)⟩,⟨(R u65 Z1689 65),(R Z5564 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6406,Z2573,Z2573⟩⟩,⟨⟨(R u15 Z301 15),Z3719,Z7140,(R u15 Z301 15)⟩,⟨Z1151,(R Z5154 u124 124),(R Z7676 u116 116),Z1151⟩,⟨(R u117 Z1905 117),(R (R Z5740 u103 103) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z543,Z3882,Z7252,Z543⟩,⟨Z1346,(R (R Z5300 u87 87) u124 124),(R Z7799 u110 110),Z1346⟩,⟨(R u121 Z2123 121),(R Z5858 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z6816 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4417,(R Z7388 u110 110),(R u15 Z717 15)⟩,⟨(R u32 Z1501 32),Z5411,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2275 112),Z6130,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3258 u128 128),Z6922,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3578,(R Z7049 u110 110),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4724 u124 124) u126 126),Z7554,(R u68 Z1008 68)⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨Z2623,Z6470,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z353 4),Z3743,Z7177,(R u4 Z353 4)⟩,⟨Z1224,Z5189,Z7702,Z1224⟩,⟨Z1949,Z5764,Z1949,Z1949⟩,⟨(R u53 Z2809 53),Z6714,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4178 u124 124),(R Z7279 u110 110),(R u68 Z580 68)⟩,⟨Z1378,Z5319,(R (R Z7844 u110 110) u116 116),Z1378⟩,⟨Z2166,Z5958,Z2166,Z2166⟩,⟨(R u121 Z2981 121),Z6843,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4520 u103 103),(R Z7421 u116 116),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1554 32),Z5453,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2344 u110 110),Z6193,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3319,Z6947,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,Z6983,(R u1 Z14 1)⟩,⟨Z891,Z4604,Z7446,Z891⟩,⟨Z1592,(R Z5500 u124 124),Z1592,Z1592⟩,⟨(R u15 Z2419 15),Z6274,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u1 Z182 1),Z3642,(R Z7093 u116 116),(R u1 Z182 1)⟩,⟨Z1098,Z5078,Z7606,Z1098⟩,⟨Z1805,Z5698,Z1805,Z1805⟩,⟨Z2689,Z6533,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z421 65),Z3800,(R Z7200 u116 116),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5227 u87 87),Z7736,(R u121 Z1280 121)⟩,⟨Z2031,(R Z5793 u124 124),Z2031,Z2031⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4272 u103 103),Z7334,(R Z651 u79 79)⟩,⟨Z1423,(R Z5365 u103 103),Z1423,Z1423⟩,⟨Z2212,Z6033,Z2212,Z2212⟩,⟨(R u64 Z3057 64),Z6884,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7003,(R u65 Z32 65)⟩,⟨Z922,Z4678,(R Z7466 u116 116),Z922⟩,⟨(R u32 Z1617 32),(R Z5538 u103 103),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),(R Z6342 u116 116),(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨Z251,Z3689,(R Z7124 u110 110),Z251⟩,⟨Z1123,Z5133,Z7655,Z1123⟩,⟨(R u4 Z1838 4),(R Z5719 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6570,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3858,(R Z7236 u116 116),(R u78 Z478 78)⟩,⟨Z1325,(R Z5273 u87 87),(R Z7761 u116 116),Z1325⟩,⟨(R Z2079 u103 103),(R Z5829 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2929 57),Z6776,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4360 u124 124),(R Z7360 u116 116),(R (R u78 Z704 78) u110 110)⟩,⟨Z1473,(R Z5388 u126 126),Z1473,Z1473⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R u64 Z3171 64),Z6907,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,(R Z7031 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z4709 u124 124),(R Z7510 u116 116),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),(R Z5579 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6418,Z2585,Z2585⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3725,Z7153,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1182,(R Z5162 u124 124),Z7689,Z1182⟩,⟨(R Z1919 u103 103),(R (R Z5745 u103 103) u126 126),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2760 53),(R Z6646 u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3886,Z7257,(R u4 Z548 4)⟩,⟨Z1363,(R (R Z5305 u87 87) u126 126),Z7805,Z1363⟩,⟨Z2131,(R Z5863 u124 124),Z2131,Z2131⟩,⟨Z2946,(R Z6825 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z721 15),Z4480,Z7398,(R u15 Z721 15)⟩,⟨Z1507,(R Z5416 u124 124),Z1507,Z1507⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨Z3263,(R Z6928 u110 110),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,Z7062,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4729 u126 126),Z7567,(R u53 Z1027 53)⟩,⟨Z1752,(R Z5670 u126 126),Z1752,Z1752⟩,⟨Z2658,Z6493,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z367 68),Z3763,Z7182,(R u68 Z367 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5193 u87 87),(R Z7708 u110 110),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z1972 u110 110),Z5774,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z6719,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4186,(R Z7285 u116 116),(R u68 Z587 68)⟩,⟨Z1386,(R Z5325 u126 126),Z1386,Z1386⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u57 Z3000 57),(R Z6852 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z833,(R Z4540 u103 103),Z7426,Z833⟩,⟨(R u32 Z1558 32),(R (R Z5461 u103 103) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2353,Z6206,Z2353,Z2353⟩,⟨Z3337,(R Z6957 u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z6988 u110 110),(R u65 Z20 65)⟩,⟨Z897,(R Z4612 u124 124),Z7450,Z897⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5504 u126 126),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2430 112),Z6298,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3649,Z7108,(R u65 Z207 65)⟩,⟨Z1107,Z5087,Z7635,Z1107⟩,⟨(R Z1816 u103 103),(R Z5702 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2722 53),Z6541,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3806,(R Z7213 u116 116),(R u65 Z428 65)⟩,⟨Z1299,(R Z5234 u87 87),Z7743,Z1299⟩,⟨Z2046,(R Z5804 u124 124),Z2046,Z2046⟩,⟨(R (R Z2910 u116 116) u128 128),Z6752,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4302 u124 124),Z7343,(R u78 Z683 78)⟩,⟨(R Z1444 u124 124),(R (R Z5370 u103 103) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨(R u64 Z3070 64),Z6892,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R Z7007 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,(R Z4684 u124 124),(R Z7475 u110 110),Z941⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5549 u126 126),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6362,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3694,Z7131,(R u78 Z263 78)⟩,⟨Z1127,Z5137,(R Z7663 u110 110),Z1127⟩,⟨(R u68 Z1857 68),(R (R Z5723 u103 103) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6594 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z3873,Z7242,Z493⟩,⟨Z1330,(R Z5280 u87 87),(R Z7772 u110 110),Z1330⟩,⟨(R u57 Z2095 57),(R (R Z5835 u124 124) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6785,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4376,Z7367,(R u15 Z709 15)⟩,⟨Z1485,Z5403,Z1485,Z1485⟩,⟨Z2246,Z6102,Z2246,Z2246⟩,⟨Z3183,Z6911,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3550,Z7038,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R Z4713 u126 126),(R Z7518 u110 110),(R u4 Z984 4)⟩,⟨Z1718,(R (R Z5584 u124 124) u126 126),Z1718,Z1718⟩,⟨(R Z2608 u116 116),(R Z6434 u110 110),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3730,Z7160,(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),(R Z5170 u126 126),(R Z7693 u110 110),(R u32 Z1191 32)⟩,⟨Z1937,(R (R Z5751 u103 103) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z6666 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4128,(R Z7261 u110 110),(R u4 Z557 4)⟩,⟨Z1368,(R (R (R Z5310 u87 87) u124 124) u126 126),(R Z7821 u116 116),Z1368⟩,⟨Z2148,(R Z5868 u126 126),Z2148,Z2148⟩,⟨(R u57 Z2950 57),Z6831,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4498,Z7405,(R u15 Z725 15)⟩,⟨(R u32 Z1515 32),Z5422,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2316,(R Z6162 u116 116),Z2316,Z2316⟩,⟨(R u64 Z3269 64),Z6936,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,Z7068,(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z5057 u87 87),Z7578,(R u53 Z1043 53)⟩,⟨Z1762,(R Z5677 u124 124),Z1762,Z1762⟩,⟨Z2665,Z6502,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3780,Z7188,(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R (R Z5206 u87 87) u126 126),(R Z7714 u110 110),(R u57 Z1239 57)⟩,⟨(R Z1976 u110 110),Z5778,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2833 117),Z6725,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z595,(R Z4208 u87 87),Z7295,Z595⟩,⟨Z1390,Z5330,Z1390,Z1390⟩,⟨(R Z2185 u110 110),Z5989,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3010 57),Z6858,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R (R Z4546 u103 103) u126 126),(R Z7430 u110 110),Z859⟩,⟨(R u32 Z1562 32),Z5472,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6222,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3352,(R Z6967 u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z6994,(R u65 Z24 65)⟩,⟨Z905,Z4634,Z7455,Z905⟩,⟨(R u32 Z1609 32),(R Z5508 u126 126),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 Z2485 112),Z6310,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R Z7114 u110 110),(R u65 Z214 65)⟩,⟨Z1114,Z5111,(R Z7641 u116 116),Z1114⟩,⟨(R u4 Z1825 4),(R Z5706 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6549,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3830,Z7220,Z440⟩,⟨Z1308,(R Z5257 u87 87),Z7749,Z1308⟩,⟨(R Z2056 u48 48),(R Z5811 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2918 57),Z6756,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4309,(R Z7349 u110 110),(R u78 Z690 78)⟩,⟨Z1450,Z5374,Z1450,Z1450⟩,⟨Z2225,Z6061,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6897 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3506,(R Z7012 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,Z4696,(R Z7483 u110 110),Z958⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5557 u126 126),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3712,(R Z7135 u116 116),Z277⟩,⟨Z1137,(R (R Z5145 u103 103) u124 124),(R Z7671 u116 116),Z1137⟩,⟨(R u53 Z1874 53),(R (R Z5729 u103 103) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z529,Z3877,(R Z7246 u116 116),Z529⟩,⟨Z1338,(R Z5287 u87 87),(R Z7787 u110 110),Z1338⟩,⟨(R u121 Z2115 121),(R Z5854 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2938 121),Z6798,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4409 u124 124),(R Z7373 u110 110),(R u15 Z713 15)⟩,⟨Z1497,Z5407,Z1497,Z1497⟩,⟨(R Z2268 u48 48),Z6118,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3254,(R Z6915 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,Z7044,(R u4 Z154 4)⟩,⟨(R u4 Z990 4),Z4718,(R Z7527 u110 110),(R u4 Z990 4)⟩,⟨Z1736,(R (R Z5660 u103 103) u124 124),Z1736,Z1736⟩,⟨Z2613,Z6454,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3737,(R Z7167 u110 110),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),Z5183,Z7698,(R u32 Z1200 32)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u117 Z2786 117),(R Z6690 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4160,Z7267,(R u4 Z564 4)⟩,⟨Z1374,Z5315,(R Z7837 u110 110),Z1374⟩,⟨Z2157,(R (R Z5872 u124 124) u126 126),Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z6836,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4505 u126 126),Z7412,(R u15 Z731 15)⟩,⟨(R u78 Z1534 78),Z5430,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2321,Z6178,Z2321,Z2321⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6941,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,Z7076,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z5065 u87 87),(R Z7586 u116 116),(R u117 Z1067 117)⟩,⟨Z1773,(R Z5684 u124 124),Z1773,Z1773⟩,⟨Z2671,Z6514,Z2671,Z2671⟩⟩,⟨⟨Z387,Z3787,Z7192,Z387⟩,⟨(R u121 Z1265 121),(R (R Z5211 u87 87) u103 103),(R Z7721 u116 116),(R u121 Z1265 121)⟩,⟨Z1986,Z5782,Z1986,Z1986⟩,⟨Z2865,Z6731,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z615 15),(R Z4236 u87 87),Z7299,(R u15 Z615 15)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R Z6865 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z877,Z4572,Z7435,Z877⟩,⟨Z1566,(R Z5479 u126 126),Z1566,Z1566⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨Z3359,Z6973,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37709 ok37709)
