import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 835612) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1622086) (lf 44535523106831) (lf 44535523106831)) (lf 3178785)) (node (node (lf 9597722763) (lf 8265060166213724373022) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1080989263351119972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123159866572952) (lf 3424615)) (node (node (lf 83572884127876) (lf 11677925422) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564823) (lf 6789077440436839301140) (lf 1564823) (lf 1564823)) (lf 909421) (lf 86869874556935)) (node (node (lf 10478020867438799962124) (lf 8855364999165921312826) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 114359544709146) (lf 1613893) (lf 1613893)) (lf 1085498367650955440) (lf 16912523388))) (node (node (node (lf 1597579) (lf 113257751363612) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 8855365009061525962828) (lf 11879653541) (lf 11879653541)) (lf 1712209) (lf 3277113)) (node (node (lf 774698310208405636) (lf 1026907584512950302) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 5903651734897633214476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16980385997) (lf 3252619)) (node (node (lf 5972893717) (lf 12080300084) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455803985946) (lf 91269397528596) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8389533805) (lf 95666572345390)) (node (node (lf 88521357615255) (lf 113263388508236) (lf 88521357615255) (lf 88521357615255)) (node (lf 927851487757353094) (lf 114359947362336) (lf 927851487757353094) (lf 927851487757353094)) (lf 66527500640313) (lf 138547391594580))) (node (node (node (lf 581639) (lf 125352782102556) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 113258154082382) (lf 11745468587) (lf 11745468587)) (lf 132506252353681) (lf 3375437)) (node (node (lf 1140973581) (lf 11543429164) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 96766418878476) (lf 797232803100295312) (lf 797232803100295312)) (lf 1876069) (lf 3408255)) (node (node (lf 32437673631771) (lf 1026919677798547508) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 127553281785876) (lf 68723570860061) (lf 68723570860061)) (lf 16980484301) (lf 927843786745823290)) (node (node (lf 1318945) (lf 13825261646) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 101166210285606) (lf 14564270277) (lf 14564270277)) (lf 210015244632126) (lf 138547391594616))) (node (node (node (lf 1646727) (lf 837756400565698590) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 125352379449428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12544308434414017740820) (lf 3391835)) (node (node (lf 14027071633) (lf 1008900882987483180) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 82472901722126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1908841) (lf 783713199668314119)) (node (node (lf 837756402512576650) (lf 113262180548666) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576082975) (lf 87971265249306) (lf 34638576082975) (lf 34638576082975)) (lf 16040714415) (lf 704517)) (node (node (lf 2885984291) (lf 15301640278) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 1507384) (lf 14698504387) (lf 14698504387)) (lf 3178765) (lf 12482723868)))) (node (node (node (node (lf 155659) (lf 1032220) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 16107044966) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1769560) (lf 114912858300559) (lf 114912858300559)) (lf 3195173)) (node (node (lf 10403045515) (lf 8265069173412979130398) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 138546787582054) (lf 34637904994319) (lf 34637904994319)) (lf 123159866572952) (lf 3539307)) (node (node (lf 1237015) (lf 927837186521940014) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 6936669407425293664276) (lf 66524279119913) (lf 66524279119913)) (lf 909355) (lf 918828890909671468)) (node (node (lf 18144022454295) (lf 102260353433658) (lf 18144022454295) (lf 18144022454295)) (node (lf 55531042054213) (lf 91270202834976) (lf 55531042054213) (lf 55531042054213)) (lf 679987) (lf 1089662))) (node (node (node (lf 7158066364012550996100) (lf 131948912214044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 981896877006602316) (lf 15637815465) (lf 15637815465)) (lf 62128917192781) (lf 3440955)) (node (node (lf 1171471) (lf 1080950780444147742) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 7969687071156861091852) (lf 26941189365801) (lf 26941189365801)) (lf 16913219788) (lf 3449251)) (node (node (lf 10268893333) (lf 12080431156) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 103364025614356) (lf 103916399583387) (lf 103916399583387)) (lf 7315693645) (lf 12080021511)) (node (node (lf 105014166282391) (lf 123158993305676) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528773) (lf 1310752) (lf 4899528773) (lf 4899528773)) (lf 13872496542763149099064) (lf 125353251864662))) (node (node (node (lf 1630343) (lf 8456699932) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 1135020364117360718) (lf 12550758563) (lf 12550758563)) (lf 8855446076609906966672) (lf 3457359)) (node (node (lf 5435957261) (lf 11543560236) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 104463000387596) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 13134604257418583777316) (lf 3539327)) (node (node (lf 50031738724379) (lf 98964100268084) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 87970996813846) (lf 68723570745373) (lf 68723570745373)) (lf 7584211047) (lf 102263641784378)) (node (node (lf 53328528777233) (lf 13825458254) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143177) (lf 107763280150566) (lf 15638143177) (lf 15638143177)) (lf 3227907) (lf 86867055984668))) (node (node (node (lf 1646725) (lf 10603905054) (lf 1646725) (lf 1646725)) (node (lf 103915460059277) (lf 8456699988) (lf 103915460059277) (lf 103915460059277)) (lf 1540279456911474710) (lf 3539291)) (node (node (lf 10134659219) (lf 8043591159733843034158) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 7969714093854136991758) (lf 103916265447573) (lf 103916265447573)) (lf 66527500755017) (lf 837756401169678366)) (node (node (lf 981886983751221386) (lf 123157785346106) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432179320012783646) (lf 6936768489915630878746) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 62129856716849) (lf 14630469637)) (node (node (lf 1351717) (lf 16912449622) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 1540156) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3227925) (lf 102260353220636)))) (node (node (node (node (lf 1138821) (lf 981896874993221660) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 16107110512) (lf 3825541157) (lf 3825541157)) (lf 113813078204559) (lf 3522861)) (node (node (lf 13624369291) (lf 86869874999326) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 78074720927756) (lf 105015240155279) (lf 105015240155279)) (lf 190221619118106) (lf 3441009)) (node (node (lf 10671546515) (lf 9298140893534214635566) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 84672327663636) (lf 12416622761) (lf 12416622761)) (lf 1941707) (lf 1135001673023848492)) (node (node (lf 34636831121431) (lf 102263037804602) (lf 34636831121431) (lf 34636831121431)) (node (lf 1026930679425286276) (lf 101165807632416) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121131093) (lf 113258758045774))) (node (node (node (lf 565253) (lf 8053768220) (lf 565253) (lf 565253)) (node (lf 3020251171) (lf 113255469711438) (lf 3020251171) (lf 3020251171)) (lf 123709085573321) (lf 3244349)) (node (node (lf 113811198713999) (lf 98967589650476) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688721) (lf 6936696424625011425292) (lf 62125695688721) (lf 62125695688721)) (lf 193520556769360) (lf 3391869)) (node (node (lf 10805780629) (lf 12080627764) (lf 10805780629) (lf 10805780629)) (node (lf 103366643761306) (lf 8560172037099036901396) (lf 103366643761306) (lf 103366643761306)) (lf 7315497005) (lf 1026919680013271092)) (node (node (lf 105014032031887) (lf 13691191372) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286981) (lf 96768029491236) (lf 5973286981) (lf 5973286981)) (lf 208915598835772) (lf 1080983766262743130))) (node (node (node (lf 598023) (lf 95668115193886) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 119852807929940) (lf 33538393350181) (lf 33538393350181)) (lf 6107603027) (lf 3424597)) (node (node (lf 9731956877) (lf 11543756844) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 114358605185036) (lf 3959840803) (lf 3959840803)) (lf 129757943210148) (lf 1089564)) (node (node (lf 85232590957988797898440714) (lf 8855464075059188760628) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021037) (lf 103364159832086) (lf 139100906021037) (lf 139100906021037)) (lf 8523735143) (lf 102263642112058)) (node (node (lf 123705863954585) (lf 15301640276) (lf 123705863954585) (lf 123705863954585)) (node (lf 6107553867) (lf 127554489745446) (lf 6107553867) (lf 6107553867)) (lf 3514795) (lf 86869471903772))) (node (node (node (lf 1384601) (lf 10604036126) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 131949851967574) (lf 130304007577741) (lf 130304007577741)) (lf 66526426882133) (lf 3490145)) (node (node (lf 29139004465171) (lf 112161863598126) (lf 29139004465171) (lf 29139004465171)) (node (lf 103366442524820) (lf 91268994875406) (lf 103366442524820) (lf 103366442524820)) (lf 66527500738633) (lf 927828393717252126)) (node (node (lf 15944730714125) (lf 12483231802) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911243935) (lf 103364428267546) (lf 105015911243935) (lf 105015911243935)) (lf 13577312605488510795824) (lf 15301910628)) (node (node (lf 99517413499043) (lf 131956025983066) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980237) (lf 118760007204926) (lf 13758980237) (lf 13758980237)) (lf 3277079) (lf 102263037575196)))) (node (node (node (node (lf 1335431) (lf 112158642372636) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 1032312) (lf 7046897705) (lf 7046897705)) (lf 8781587041621250719886) (lf 3375413)) (node (node (lf 80999653353768227677749252) (lf 8855419026968287068190) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 6493920523659648335884) (lf 131404458745999) (lf 131404458745999)) (lf 14698496154) (lf 3359091)) (node (node (lf 2214797335) (lf 837768495193604148) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 7969714097152671875092) (lf 34638710399003) (lf 34638710399003)) (lf 1663147) (lf 95666437783598)) (node (node (lf 34636696870927) (lf 1026922978078392378) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834057990211) (lf 7969849211738563002400) (lf 47834057990211) (lf 47834057990211)) (lf 8389566517) (lf 125353251864660))) (node (node (node (lf 1613957) (lf 1080983764853276700) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 981897974504931406) (lf 3959808043) (lf 3959808043)) (lf 132505178579145) (lf 3547567)) (node (node (lf 7600842263877932630150) (lf 837764097147093036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 91268860657676) (lf 97318524526737) (lf 97318524526737)) (lf 15101272225) (lf 3506557)) (node (node (lf 14563942553) (lf 927840484922605620) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 114359142055956) (lf 33539064504349) (lf 33539064504349)) (lf 16175177901) (lf 98964502642695)) (node (node (lf 855771900802187414) (lf 13825130574) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027399367) (lf 1343524) (lf 14027399367) (lf 14027399367)) (lf 16980476092) (lf 1135032459349426276))) (node (node (node (lf 79791760605869320014184452) (lf 8855247890182446678046) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 1080983764853276756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 48933972369477) (lf 3424599)) (node (node (lf 10805715085) (lf 1080958476085788716) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 127552744914956) (lf 29140480991253) (lf 29140480991253)) (lf 57731273252903) (lf 125353251864604)) (node (node (lf 120407194820747) (lf 1080962875072053300) (lf 120407194820747) (lf 120407194820747)) (node (lf 138551150198956) (lf 6493974574551758274586) (lf 138551150198956) (lf 138551150198956)) (lf 8523735087) (lf 13825064967)) (node (node (lf 123156108132504) (lf 16912449620) (lf 123156108132504) (lf 123156108132504)) (node (lf 13758980235) (lf 103365904662576) (lf 13758980235) (lf 13758980235)) (lf 3227913) (lf 11677319196))) (node (node (node (lf 1138699) (lf 10604232734) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 119855223980122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 66526963769429) (lf 3424613)) (node (node (lf 83417800140907063963435012) (lf 119858445107246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564857) (lf 104463134605326) (lf 1564857) (lf 1564857)) (lf 131957033566376) (lf 86868263944199)) (node (node (lf 33537319477269) (lf 918836584202731578) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 104463939911706) (lf 13356277955) (lf 13356277955)) (lf 1085498367919587536) (lf 16107044871)) (node (node (lf 6641602578041397330052) (lf 15033368672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931085) (lf 1605700) (lf 13758931085) (lf 13758931085)) (lf 3473693) (lf 704540))))) (node (node (node (node (node (lf 90119) (lf 16107044892) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 15301804132) (lf 11745435815) (lf 11745435815)) (node (lf 12322920481182758551622) (lf 118761215164496) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 3211553)) (node (node (lf 10403029131) (lf 8855355976573503766558) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 1135032458745413732) (lf 1433647) (lf 1433647)) (lf 15034163352) (lf 3457383)) (node (node (lf 810731505810817156) (lf 138550143057966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1368215) (lf 82473304375316) (lf 1368215) (lf 1368215)) (lf 893003) (lf 86870479323166)) (node (node (lf 10478020865789331144716) (lf 927843785873408058) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412128323) (lf 1261594) (lf 46734412128323) (lf 46734412128323)) (lf 1085497268139327664) (lf 16912449543))) (node (node (node (lf 1335443) (lf 1135020364117164060) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 112155958083660) (lf 12416524453) (lf 12416524453)) (lf 53331750412365) (lf 3309881)) (node (node (lf 918813498284261508) (lf 1026907584915603486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 6125012663782550487052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15034171596) (lf 3375481)) (node (node (lf 3825475609) (lf 119858847760436) (lf 3825475609) (lf 3825475609)) (node (lf 11584825526706189451290) (lf 6936768486617095995412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7584194637) (lf 837768495663366196)) (node (node (lf 88521357615247) (lf 13690896460) (lf 88521357615247) (lf 88521357615247)) (node (lf 109964519030918) (lf 114359947362336) (lf 109964519030918) (lf 109964519030918)) (lf 1693419988130267224) (lf 138547525812308))) (node (node (node (lf 1171591) (lf 8456552476) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 8855419053356566134862) (lf 11611234467) (lf 11611234467)) (lf 8855446076609906966728) (lf 3440973)) (node (node (lf 2214731791) (lf 119858310889516) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026328744) (lf 101164465455116) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 59930430971941) (lf 3441023)) (node (node (lf 50029859676187) (lf 1080962874132299828) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661785629) (lf 6936669408524805292054) (lf 33538661785629) (lf 33538661785629)) (lf 16980484269) (lf 927843786880041018)) (node (node (lf 18144022470673) (lf 131955220676686) (lf 18144022470673) (lf 18144022470673)) (node (lf 15638012101) (lf 103365233573926) (lf 15638012101) (lf 15638012101)) (lf 210015244632126) (lf 138547525828732))) (node (node (node (lf 1187973) (lf 112160789856286) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 8456552532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48934106587207) (lf 3440987)) (node (node (lf 14027202705) (lf 94566456541228) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 7969687072256372719630) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 62129454243941) (lf 783713205641134110)) (node (node (lf 981871590588432522) (lf 12482936890) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705583) (lf 90170288537626) (lf 69823216705583) (lf 69823216705583)) (lf 131957436039342) (lf 1089622)) (node (node (lf 11208532131) (lf 835670) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 127555697705016) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 918836583665713180)))) (node (node (node (node (lf 286731) (lf 927853678659469340) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 983142) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967751) (lf 1900648) (lf 131405666967751) (lf 131405666967751)) (lf 3375405)) (node (node (lf 11476787339) (lf 8855364983772758523934) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 8456700006) (lf 34637770743847) (lf 34637770743847)) (lf 1794139) (lf 3285391)) (node (node (lf 47830836387863) (lf 927837188803641390) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279119897) (lf 7010456383720266088468) (lf 66524279119897) (lf 66524279119897)) (lf 614443) (lf 94566926155820)) (node (node (lf 18144022454287) (lf 1080966172667183162) (lf 18144022454287) (lf 18144022454287)) (node (lf 55531042086981) (lf 6936768493214165762080) (lf 55531042086981) (lf 55531042086981)) (lf 203417436438578) (lf 1032199))) (node (node (node (lf 106501) (lf 8053751836) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 112158642585676) (lf 15637881001) (lf 15637881001)) (lf 101553310987325458780586000) (lf 3473723)) (node (node (lf 43433863667727) (lf 86869875294238) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365777) (lf 84671790792716) (lf 26941189365777) (lf 26941189365777)) (lf 16913268940) (lf 3187075)) (node (node (lf 10805780631) (lf 131953475846196) (lf 10805780631) (lf 10805780631)) (node (lf 104466222637226) (lf 103364025614356) (lf 104466222637226) (lf 104466222637226)) (lf 7315693613) (lf 918833288956182580)) (node (node (lf 105014166282383) (lf 125358016593996) (lf 105014166282383) (lf 105014166282383)) (node (lf 5436416071) (lf 127554087092256) (lf 5436416071) (lf 5436416071)) (lf 2072701) (lf 9060679766))) (node (node (node (lf 139271) (lf 138546921832476) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 113258154213454) (lf 12550758539) (lf 12550758539)) (lf 8855446076609906933904) (lf 3342673)) (node (node (lf 3288604689) (lf 131952938975276) (lf 3288604689) (lf 3288604689)) (node (lf 1080961228892078224) (lf 104463000387596) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 13134604257418382180388) (lf 98964972404764)) (node (node (lf 50031738740763) (lf 98964502921268) (lf 50031738740763) (lf 50031738740763)) (node (lf 11658617006051033448476) (lf 87970996813846) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 8523751535) (lf 1080966174076698682)) (node (node (lf 10625473221738958618640) (lf 704596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 108862791794726) (lf 1663051) (lf 1663051)) (lf 3260675) (lf 86867190202396))) (node (node (node (lf 1253521) (lf 119857371365406) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 138546921832532) (lf 103915728511141) (lf 103915728511141)) (lf 12617969311018801217558) (lf 3318163)) (node (node (lf 10403094675) (lf 102266258800686) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 87970459942926) (lf 101716973625493) (lf 101716973625493)) (lf 66527500754985) (lf 10604290078)) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832476190) (lf 96767358402586) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 62129454063665) (lf 14630821978)) (node (node (lf 55528894308389) (lf 1032278) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124496039062568972) (lf 107764890763326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3277077) (lf 981886979388424220)))) (node (node (node (node (lf 1204357) (lf 1080976068271767580) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 138554572243056) (lf 7046766629) (lf 7046766629)) (lf 131405532684431) (lf 3211569)) (node (node (lf 1155085) (lf 1080950779504410654) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 5682263784414951669772) (lf 131404458762415) (lf 131404458762415)) (lf 1558295504352788506) (lf 3457393)) (node (node (lf 711652314142883974) (lf 1135002771931316270) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 6493974571253223391252) (lf 12416622745) (lf 12416622745)) (lf 1941675) (lf 11678031918)) (node (node (lf 34636831121423) (lf 8265123232001670463546) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026932878649892996) (lf 7010609512704666730528) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8121131061) (lf 113258154016773))) (node (node (node (lf 1155205) (lf 138546787303452) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 981897974504915022) (lf 3959791659) (lf 3959791659)) (lf 132505178595529) (lf 3244351)) (node (node (lf 113811198828687) (lf 8855247897879028072492) (lf 113811198828687) (lf 113811198828687)) (node (lf 11215841098488869093392) (lf 87970325725196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 193520556769312) (lf 3416479)) (node (node (lf 12416393365) (lf 918833285667848244) (lf 12416393365) (lf 12416393365)) (node (lf 104466155389082) (lf 107762072190996) (lf 104466155389082) (lf 104466155389082)) (lf 16175177957) (lf 98964972814388)) (node (node (lf 105014031999119) (lf 138552156323916) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973352521) (lf 103365099356196) (lf 5973352521) (lf 5973352521)) (lf 208915598770236) (lf 119855693889626))) (node (node (node (lf 335889) (lf 783713205037154334) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 131948912230484) (lf 26941055082509) (lf 26941055082509)) (lf 6107619411) (lf 3473749)) (node (node (lf 10805715087) (lf 918828887621337132) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 118756651761676) (lf 1482805) (lf 1482805)) (lf 1062977070777794724) (lf 229383)) (node (node (lf 102815008776339) (lf 1026919679140855860) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 104463671476246) (lf 139100905971885) (lf 139100905971885)) (lf 7449927759) (lf 13691297868)) (node (node (lf 123705863954577) (lf 835668) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893214411) (lf 1359910) (lf 13893214411) (lf 13893214411)) (lf 3383707) (lf 86869874556956))) (node (node (node (lf 1646745) (lf 131951999451166) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 8456699990) (lf 103915460010125) (lf 103915460010125)) (lf 66526963769431) (lf 3514795)) (node (node (lf 29139004497941) (lf 113261375242286) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167217803412) (lf 101164599672846) (lf 101167217803412) (lf 101167217803412)) (lf 132506789388489) (lf 86870478979102)) (node (node (lf 33537051025429) (lf 138550948364346) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 103364428267546) (lf 12819226783) (lf 12819226783)) (lf 132507192074417) (lf 1089638)) (node (node (lf 125906229436579) (lf 14630715482) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027432133) (lf 1556542) (lf 14027432133) (lf 14027432133)) (lf 3293463) (lf 13690830876)))) (node (node (node (node (lf 1597575) (lf 113255335444508) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 16912466044) (lf 11342766245) (lf 11342766245)) (lf 1071971074416656526) (lf 3424565)) (node (node (lf 81000833945388945089052676) (lf 981871588641816606) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 6936642381429482881036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15101288653) (lf 3391859)) (node (node (lf 5972893719) (lf 112162266251316) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 87970862596116) (lf 34638576115739) (lf 34638576115739)) (lf 130857723052202) (lf 95666572017710)) (node (node (lf 34636696838159) (lf 1080966173606936634) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 104464342564896) (lf 56630687948871) (lf 56630687948871)) (lf 7852564565) (lf 131950455947348))) (node (node (node (lf 122887) (lf 119854821228572) (lf 122887) (lf 122887)) (node (lf 3154468875) (lf 1026933971449725006) (lf 3154468875) (lf 3154468875)) (lf 132506252353741) (lf 3424579)) (node (node (lf 7600842271574581174406) (lf 112161729380396) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 132503030849709) (lf 6936768482219049484300) (lf 132503030849709) (lf 132503030849709)) (lf 15101206689) (lf 3539325)) (node (node (lf 14564139161) (lf 927840485056823348) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 118757188632596) (lf 68723570860085) (lf 68723570860085)) (lf 16980484325) (lf 12483338298)) (node (node (lf 855771900802187406) (lf 119860592590926) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14564270279) (lf 127554355527716) (lf 14564270279) (lf 14564270279)) (lf 25636626542) (lf 1135039056419192944))) (node (node (node (lf 1187975) (lf 810734802801426462) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 119855223881812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933972254741) (lf 3473751)) (node (node (lf 11879456909) (lf 94566456393772) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 81373390077966) (lf 33538930286613) (lf 33538930286613)) (lf 1612349146718330950) (lf 8926461980)) (node (node (lf 120409073901723) (lf 98964503199796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1135011022429913260) (lf 6936696432321592819738) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 7449731119) (lf 13825531982)) (node (node (lf 123156108132496) (lf 1032276) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893198019) (lf 104465416306736) (lf 13893198019) (lf 13893198019)) (lf 3260681) (lf 12080021532))) (node (node (node (lf 1812045835) (lf 7600977379558972555294) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 119855224127578) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526426865689) (lf 3457381)) (node (node (lf 83418980732527781374738436) (lf 123156980039726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515687) (lf 104463134605326) (lf 1515687) (lf 1515687)) (lf 128108407095464) (lf 1080950781048127518)) (node (node (lf 33537319477261) (lf 918836586618650682) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 107762474844186) (lf 13624713411) (lf 13624713411)) (lf 1085498367919587504) (lf 983045)) (node (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480269) (lf 127556503011396) (lf 15906480269) (lf 15906480269)) (lf 3490077) (lf 14630469660))))) (node (node (node (node (node (lf 155655) (lf 983068) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 138553766936676) (lf 11745419427) (lf 11745419427)) (node (lf 12322920481182758551566) (lf 1704016) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3244321)) (node (node (lf 11476770955) (lf 918821193455861790) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 125352782266468) (lf 34637904994343) (lf 34637904994343)) (lf 14564262040) (lf 3359083)) (node (node (lf 98966046916740) (lf 11677974574) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465954029718) (lf 5903651739295679725588) (lf 104465954029718) (lf 104465954029718)) (lf 892971) (lf 11543814188)) (node (node (lf 10478020867438799912972) (lf 9298086856935755857978) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55530505150531) (lf 127553684439066) (lf 55530505150531) (lf 55530505150531)) (lf 958547) (lf 16912539772))) (node (node (node (lf 1597587) (lf 113258154016796) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 112158239785036) (lf 15637749925) (lf 15637749925)) (lf 62127843434573) (lf 3359035)) (node (node (lf 918828891447050372) (lf 86869472493598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 6493947545257412608012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16913268954) (lf 3408249)) (node (node (lf 5972959257) (lf 123157382692916) (lf 5972959257) (lf 5972959257)) (node (lf 11584834533905444192282) (lf 96766955749396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7584194605) (lf 12080021509)) (node (node (lf 105014166282395) (lf 13690912844) (lf 105014166282395) (lf 105014166282395)) (node (lf 113263121064070) (lf 118757993938976) (lf 113263121064070) (lf 113263121064070)) (lf 1693419988130267192) (lf 8456404999))) (node (node (node (lf 1237127) (lf 1135039055815114780) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 981897976920883278) (lf 12550774955) (lf 12550774955)) (lf 8265082710607389065360) (lf 3457357)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 103363488743436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57731139018789) (lf 3473791)) (node (node (lf 32437539397651) (lf 98964100251700) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570810925) (lf 84672461881366) (lf 68723570810925) (lf 68723570810925)) (lf 15906480301) (lf 102263507550266)) (node (node (lf 53328528793629) (lf 13825409102) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564335817) (lf 104464745218086) (lf 14564335817) (lf 14564335817)) (lf 3162371) (lf 10603446300))) (node (node (node (lf 1253509) (lf 113260301500446) (lf 1253509) (lf 1253509)) (node (lf 103915728511147) (lf 131949449314388) (lf 103915728511147) (lf 103915728511147)) (lf 48934106488855) (lf 3473755)) (node (node (lf 1543675923) (lf 94566456688684) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 84671925010446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 66527500755045) (lf 810734803271188510)) (node (node (lf 981886983952621714) (lf 12482953274) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216705567) (lf 91269800181786) (lf 69823216705567) (lf 69823216705567)) (lf 1974385) (lf 704519)) (node (node (lf 11476967587) (lf 16107044950) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 104466221613116) (lf 44535388872717) (lf 44535388872717)) (lf 3178773) (lf 927843783054671900)))) (node (node (node (node (lf 286739) (lf 112155823800348) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 16912449638) (lf 3825541159) (lf 3825541159)) (lf 114912858267791) (lf 3440941)) (node (node (lf 13624270987) (lf 927828393113272350) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 138546921832550) (lf 97318524510351) (lf 97318524510351)) (lf 190221619183690) (lf 3375473)) (node (node (lf 10256524826167014998022) (lf 9298086850338686091310) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405154423310975000) (lf 7674539170375017906196) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1630363545496010794) (lf 981879285692973100)) (node (node (lf 34636831121435) (lf 102263037788218) (lf 34636831121435) (lf 34636831121435)) (node (lf 97926090784102505085681668) (lf 96767761055776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389599349) (lf 1106046))) (node (node (node (lf 172037) (lf 8456405020) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1080976069211586636) (lf 1400875) (lf 1400875)) (lf 123709085573325) (lf 3506491)) (node (node (lf 96217938927759) (lf 1134993975972691998) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688749) (lf 84671790792716) (lf 62125695688749) (lf 62125695688749)) (lf 1843297) (lf 3219847)) (node (node (lf 12416393367) (lf 12080578612) (lf 12416393367) (lf 12416393367)) (node (lf 104466222637210) (lf 104463537258516) (lf 104466222637210) (lf 104466222637210)) (lf 8389501005) (lf 98964972666932)) (node (node (lf 87421577519247) (lf 13691043916) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 7010510435711887654948) (lf 5973286983) (lf 5973286983)) (lf 208915598835820) (lf 138547525812310))) (node (node (node (lf 204807) (lf 94568603549726) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 113258154360910) (lf 1417261) (lf 1417261)) (lf 8855446076609772716176) (lf 3375445)) (node (node (lf 5436088337) (lf 11543707692) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 107761535320076) (lf 3959857203) (lf 3959857203)) (lf 128108474179749) (lf 98965106622492)) (node (node (lf 85231410240267290920763402) (lf 8855419039062914973748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399665325) (lf 91269531746326) (lf 103916399665325) (lf 103916399665325)) (lf 7584211023) (lf 1080966174210916410)) (node (node (lf 10625756950164884619280) (lf 14630469716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302231115) (lf 114360350015526) (lf 5302231115) (lf 5302231115)) (lf 3416479) (lf 981871586225405980))) (node (node (node (lf 1384593) (lf 123155906297886) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 1135026961187029078) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3375457)) (node (node (lf 10403111059) (lf 7600896323561772761134) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 87970459942926) (lf 103915996881045) (lf 103915996881045)) (lf 66528037642341) (lf 10603446279)) (node (node (lf 18143888236557) (lf 12483084346) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 101165404979226) (lf 12819325103) (lf 12819325103)) (lf 13577312605488510992464) (lf 14630469639)) (node (node (lf 55528894341157) (lf 125358956118106) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531337228) (lf 108864402407486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3162391) (lf 1008908577555300380)))) (node (node (node (node (lf 1138823) (lf 112158239719452) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 16107159664) (lf 3825606697) (lf 3825606697)) (lf 1071971074416656582) (lf 3260721)) (node (node (lf 42333143965709) (lf 86869875015710) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 5903624713299868942348) (lf 131403519221903) (lf 131403519221903)) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 6789122476433113088020) (lf 101716906541208) (lf 101716906541208)) (lf 1958091) (lf 11678048302)) (node (node (lf 17044242358287) (lf 981886981804605498) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 103364830920736) (lf 1630279) (lf 1630279)) (lf 8389566565) (lf 113258154016775))) (node (node (node (lf 1220741) (lf 8456421404) (lf 1220741) (lf 1220741)) (node (lf 3020251147) (lf 1135020364117213262) (lf 3020251147) (lf 3020251147)) (lf 132506252353743) (lf 3309887)) (node (node (lf 6420178585566483398790) (lf 810742499382820908) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11216124826914660876304) (lf 87970325725196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 193520556703776) (lf 3441021)) (node (node (lf 14563877013) (lf 8855355988668131672116) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 108861583835156) (lf 1548349) (lf 1548349)) (lf 16980517101) (lf 98964972961844)) (node (node (lf 7010483411371519295630) (lf 13691240524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047159881) (lf 103365099356196) (lf 7047159881) (lf 7047159881)) (lf 1711436585663037500) (lf 125353252028516))) (node (node (node (lf 335897) (lf 98966650126366) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 138546787303508) (lf 33538393350157) (lf 33538393350157)) (lf 6107586627) (lf 3490133)) (node (node (lf 11879456911) (lf 918828890037256236) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 118756651761676) (lf 31339638579237) (lf 31339638579237)) (lf 127558718357668) (lf 1105948)) (node (node (lf 120407194820755) (lf 1026919679543509044) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916332548268) (lf 104463671476246) (lf 103916332548268) (lf 103916332548268)) (lf 7449927727) (lf 13691314252)) (node (node (lf 88521290481808) (lf 16107044948) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980291) (lf 127554489745446) (lf 13758980291) (lf 13758980291)) (lf 3178761) (lf 11543085084))) (node (node (node (lf 1646761) (lf 10604183582) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 138546921832534) (lf 130304812884109) (lf 130304812884109)) (lf 66526426882121) (lf 3375461)) (node (node (lf 46731190542357) (lf 11677630510) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366241058964) (lf 103363622961166) (lf 103366241058964) (lf 103366241058964)) (lf 132506789388457) (lf 86870478995486)) (node (node (lf 33537051025421) (lf 12483280954) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015844126878) (lf 7969849208440028119066) (lf 105015844126878) (lf 105015844126878)) (lf 132507191877809) (lf 16107044869)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906513101) (lf 108864805060676) (lf 15906513101) (lf 15906513101)) (lf 3162395) (lf 13825064988)))) (node (node (node (node (lf 1204363) (lf 981897974504865820) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 927853679062138956) (lf 12416524455) (lf 12416524455)) (lf 1071971074416623758) (lf 3178809)) (node (node (lf 81000834017453136398098436) (lf 8855446048566051340318) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 81373255860236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16980386011) (lf 3424627)) (node (node (lf 2214797333) (lf 113261777895476) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455804051498) (lf 87970862596116) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1941613) (lf 981880382318559239)) (node (node (lf 10551816850933027127310) (lf 102263038083130) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 98530627489893313900199942) (lf 104464342564896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7852564533) (lf 8926462036))) (node (node (node (lf 188423) (lf 1135026961187029020) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 113257751429198) (lf 3959775267) (lf 3959775267)) (lf 132505178579089) (lf 3227973)) (node (node (lf 7600842271574514024582) (lf 113261241024556) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132503030849705) (lf 7969786150348663422988) (lf 132503030849705) (lf 132503030849705)) (lf 123709622460577) (lf 3359103)) (node (node (lf 7969822190145161576596) (lf 927840487741177908) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 118757188632596) (lf 33539064438813) (lf 33539064438813)) (lf 15906676941) (lf 12482723847)) (node (node (lf 855771900802154638) (lf 123159127523406) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638012103) (lf 96768163708966) (lf 15638012103) (lf 15638012103)) (lf 210015244632126) (lf 1135039056553410672))) (node (node (node (lf 1253511) (lf 102265185058846) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 123153758814292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 12544308436063486623812) (lf 3227993)) (node (node (lf 14026940557) (lf 94566456410156) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 81373390077966) (lf 31339638464533) (lf 31339638464533)) (lf 1612349146718330918) (lf 138547391594524)) (node (node (lf 120409073868947) (lf 1135006070600597556) (lf 120409073868947) (lf 120409073868947)) (node (lf 138551150149804) (lf 7969714100451206758426) (lf 138551150149804) (lf 138551150149804)) (lf 16175194319) (lf 1089620)) (node (node (lf 123156108083344) (lf 14630469718) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698537163) (lf 118759067680816) (lf 14698537163) (lf 14698537163)) (lf 3293449) (lf 1080962874132037660))) (node (node (node (lf 2885787659) (lf 918821191039942686) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 1135032458745266276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 103971162662587912732344344) (lf 3506533)) (node (node (lf 83418980840614172431630340) (lf 125356003328046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515671) (lf 118756785979406) (lf 1515671) (lf 1515671)) (lf 131957033337000) (lf 1134993976576671774)) (node (node (lf 33537050976269) (lf 927843783457488954) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 107762474844186) (lf 13624729795) (lf 13624729795)) (lf 8892402629997261095088) (lf 1089656)) (node (node (lf 8412526037914533249156) (lf 15033417824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 118760544075846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3522845) (lf 15033171996))))) (node (node (node (node (node (lf 548871) (lf 16912449564) (lf 548871) (lf 548871)) (node (lf 783718705347707014) (lf 15301853284) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322920480632667160590) (lf 127557308317776) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3277089)) (node (node (lf 13624254603) (lf 918821193858514974) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 131949851967590) (lf 26941189316623) (lf 26941189316623)) (lf 123159866572952) (lf 3457387)) (node (node (lf 98966248267908) (lf 918829987132964910) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 6125012668180596998164) (lf 1515577) (lf 1515577)) (lf 909387) (lf 11543830572)) (node (node (lf 1302559) (lf 927843786276061242) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 91270202834976) (lf 55530505183301) (lf 55530505183301)) (lf 958515) (lf 1032197))) (node (node (node (lf 1597603) (lf 5772050460) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 112158642438220) (lf 12416589993) (lf 12416589993)) (lf 62128917192783) (lf 3391803)) (node (node (lf 918828891648401540) (lf 86869875146782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 6936669403027247153164) (lf 1450033) (lf 1450033)) (lf 138553499271372) (lf 3424633)) (node (node (lf 5973155865) (lf 125356405981236) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 7969822183543728963604) (lf 105016045559963) (lf 105016045559963)) (lf 8389501029) (lf 12080685108)) (node (node (lf 88521357582479) (lf 119860458373196) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 118757993938976) (lf 1646665) (lf 1646665)) (lf 1693419988130136120) (lf 9060728916))) (node (node (node (lf 1368199) (lf 131949851967516) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1008919574685155406) (lf 12550791339) (lf 12550791339)) (lf 8855378520966094717072) (lf 3490125)) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 103363488743436) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13134604257418583777348) (lf 3506559)) (node (node (lf 32437539397643) (lf 98964502904884) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810909) (lf 6936696430122569564182) (lf 68723570810909) (lf 68723570810909)) (lf 1957999) (lf 102263641767994)) (node (node (lf 53328528777241) (lf 138552290541646) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077641) (lf 104464745218086) (lf 15638077641) (lf 15638077641)) (lf 3195139) (lf 918821190502694940))) (node (node (node (lf 1384581) (lf 10603888670) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 131949851967572) (lf 97318390292621) (lf 97318390292621)) (lf 1540279456911474758) (lf 3490139)) (node (node (lf 1812111379) (lf 98967723868206) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 84671925010446) (lf 103916265447589) (lf 103916265447589)) (lf 66528037642343) (lf 837756396002066439)) (node (node (lf 981886983952621706) (lf 119859250413626) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216607263) (lf 91269800181786) (lf 69823216607263) (lf 69823216607263)) (lf 62129856913489) (lf 1106006)) (node (node (lf 93469629776035) (lf 983126) (lf 93469629776035) (lf 93469629776035)) (node (lf 12249124497688531386436) (lf 118759872987196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3195157) (lf 102260219002908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155958018076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1032294) (lf 3288670245) (lf 3288670245)) (lf 131405666967695) (lf 3457325)) (node (node (lf 11476885643) (lf 1080950779504394270) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 1135039055949430896) (lf 97318524477583) (lf 97318524477583)) (lf 190221619183642) (lf 3408241)) (node (node (lf 10671562903) (lf 1080959575597416494) (lf 10671562903) (lf 10671562903)) (node (lf 11511308765289616048152) (lf 84672327663636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1958125) (lf 1026915281966759980)) (node (node (lf 18144022421519) (lf 1135009369000951866) (lf 18144022421519) (lf 18144022421519)) (node (lf 918844288368394372) (lf 7969822190140798730272) (lf 918844288368394372) (lf 918844288368394372)) (lf 8121131109) (lf 1008918473160097799))) (node (node (node (lf 303109) (lf 131948912230428) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 112158642733132) (lf 3154485291) (lf 3154485291)) (lf 132505178595533) (lf 3522875)) (node (node (lf 113810124972175) (lf 95669054717996) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688745) (lf 6493974566855176880140) (lf 62125695688745) (lf 62125695688745)) (lf 53332287299617) (lf 3375485)) (node (node (lf 14563877015) (lf 138550545711156) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844155546) (lf 104463537258516) (lf 855787295844155546) (lf 855787295844155546)) (lf 8389500973) (lf 981883683739484212)) (node (node (lf 105014032031895) (lf 131955086458956) (lf 105014032031895) (lf 105014032031895)) (node (lf 5436416069) (lf 91270471270436) (lf 5436416069) (lf 5436416069)) (lf 1711436585663037500) (lf 1026940570734198874))) (node (node (node (lf 335879) (lf 774706005782396958) (lf 335879) (lf 335879)) (node (lf 24741897609229) (lf 1135020364251758670) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 3391829)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 108861046964236) (lf 3557187603) (lf 3557187603)) (lf 129757943210180) (lf 229381)) (node (node (lf 85232590831888008332066826) (lf 981883682867068980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 7010609507207108591638) (lf 139100906021045) (lf 139100906021045)) (lf 7584210991) (lf 102263037575175)) (node (node (lf 10625756950164750401552) (lf 15033172052) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107537483) (lf 118758396592166) (lf 6107537483) (lf 6107537483)) (lf 3449251) (lf 1008893184392282140))) (node (node (node (lf 1646737) (lf 125354929586206) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 119855223881814) (lf 103915728511117) (lf 103915728511117)) (lf 53332287348821) (lf 3408225)) (node (node (lf 1220629) (lf 837765193840148526) (lf 1220629) (lf 1220629)) (node (lf 103366442524836) (lf 90169483231246) (lf 103366442524836) (lf 103366442524836)) (lf 62129454227529) (lf 10604306462)) (node (node (lf 33537319477275) (lf 131953878499386) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325087) (lf 7010609509406131847194) (lf 12819325087) (lf 12819325087)) (lf 13577312605488510992432) (lf 14630838362)) (node (node (lf 88253503491431971867082756) (lf 14630568026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 114361960628286) (lf 112713566560397) (lf 112713566560397)) (lf 3211543) (lf 102262634922012)))) (node (node (node (node (lf 1204359) (lf 1135019264605519900) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 16912449656) (lf 7046832169) (lf 7046832169)) (lf 936862535504150670) (lf 3309873)) (node (node (lf 42334217805837) (lf 8265123216608507674654) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 6124985642184786214924) (lf 105015105904783) (lf 105015105904783)) (lf 14698504347) (lf 3539313)) (node (node (lf 1677910037) (lf 8855274923874838855732) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 6936696429023057936404) (lf 1531963) (lf 1531963)) (lf 1958059) (lf 927837189810274350)) (node (node (lf 34636696870935) (lf 1008908579568877626) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687899719) (lf 103364830920736) (lf 56630687899719) (lf 56630687899719)) (lf 8389566549) (lf 9060401236))) (node (node (node (lf 1351813) (lf 1008926169741606940) (lf 1351813) (lf 1351813)) (node (lf 3154468899) (lf 113258154065998) (lf 3154468899) (lf 3154468899)) (lf 123709085573265) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 102266124582956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 90169349013516) (lf 97318524526761) (lf 97318524526761)) (lf 15101272273) (lf 3473789)) (node (node (lf 12416458905) (lf 918833288486420532) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 114359142055956) (lf 33539064504365) (lf 33539064504365)) (lf 16175177933) (lf 98964502642693)) (node (node (lf 720663361889681550) (lf 13825114190) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490512069) (lf 104464611000356) (lf 13490512069) (lf 13490512069)) (lf 16980484285) (lf 125352379449351))) (node (node (node (lf 598057) (lf 7600869293167915466782) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 8456421460) (lf 33538124849165) (lf 33538124849165)) (lf 6107586579) (lf 3408215)) (node (node (lf 14026940559) (lf 981879282807242796) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 1146892) (lf 31339638579221) (lf 31339638579221)) (lf 129757741613220) (lf 119855693643804)) (node (node (lf 102815008776331) (lf 98964503052340) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198964) (lf 1228822) (lf 138551150198964) (lf 138551150198964)) (lf 8523735119) (lf 13825515598)) (node (node (lf 1008894837821472912) (lf 983124) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14698520779) (lf 101166881374256) (lf 14698520779) (lf 14698520779)) (lf 3211529) (lf 94566456066076))) (node (node (node (lf 7379454317793767374980) (lf 138549069316126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 1080983764853375066) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 66526426882073) (lf 3391845)) (node (node (lf 46732801187861) (lf 11677646894) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 7969849201842958352398) (lf 12819308695) (lf 12819308695)) (lf 131957033566408) (lf 1026907585385365534)) (node (node (lf 18143888187405) (lf 7600977394952135344186) (lf 18143888187405) (lf 18143888187405)) (node (lf 11880072519325024026691) (lf 104463939911706) (lf 11880072519325024026691) (lf 11880072519325024026691)) (lf 132507057660081) (lf 16107217008)) (node (node (lf 125906229502117) (lf 14630764634) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027432077) (lf 118760409858116) (lf 14027432077) (lf 14027432077)) (lf 3375389) (lf 688156)))) (node (node (node (node (lf 1335435) (lf 1080977167783411740) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 927853679196356684) (lf 15637749927) (lf 15637749927)) (lf 1071970524325265550) (lf 3211577)) (node (node (lf 112711552835723) (lf 1026907583304990750) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 81373255860236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16980336845) (lf 3506547)) (node (node (lf 3825410069) (lf 12080283700) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455804051482) (lf 90169885884436) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7584194661) (lf 1080959577141149742)) (node (node (lf 10551816850382935736334) (lf 1135009369135480890) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 927851487757353094) (lf 108862389141536) (lf 927851487757353094) (lf 927851487757353094)) (lf 7852433461) (lf 9060679764))) (node (node (node (lf 319495) (lf 119855223881756) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 1135020364117229646) (lf 3959775243) (lf 3959775243)) (lf 132506252353737) (lf 3211591)) (node (node (lf 1187857) (lf 11543412780) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 96766418878476) (lf 132503030849681) (lf 132503030849681)) (lf 123709555343520) (lf 3383707)) (node (node (lf 1269787) (lf 981883680853753908) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1212436) (lf 68723570860077) (lf 68723570860077)) (lf 15906676909) (lf 918836587491065914)) (node (node (lf 855771350710796430) (lf 125358150811726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399365) (lf 101166210285606) (lf 14027399365) (lf 14027399365)) (lf 25636626494) (lf 131950456062064))) (node (node (node (lf 1384583) (lf 8264979101420431556638) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1080989262411497556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12544308436063486623764) (lf 3359067)) (node (node (lf 11879587985) (lf 981879284820557868) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 82472901722126) (lf 33538661720085) (lf 33538661720085)) (lf 1612349146650951718) (lf 8455946247)) (node (node (lf 120409073868939) (lf 112162668904506) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 87971265249306) (lf 1564735) (lf 1564735)) (lf 16175194287) (lf 1106004)) (node (node (lf 2617548835) (lf 15033172054) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 1441840) (lf 13893197963) (lf 13893197963)) (lf 3326217) (lf 98964502642716))) (node (node (node (lf 1812062219) (lf 918821191174160414) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 125352782119012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15034163400) (lf 3359079)) (node (node (lf 810731505810817156) (lf 131953073193006) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819161239) (lf 1163278) (lf 12819161239) (lf 12819161239)) (lf 1080992018976014504) (lf 86870345105438)) (node (node (lf 10478020867438799962132) (lf 8043708259921224646714) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 111063963566275) (lf 108861986488346) (lf 111063963566275) (lf 111063963566275)) (lf 1085498367919390896) (lf 983047)) (node (node (lf 8412526040113757855876) (lf 15301656676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695823) (lf 118760544075846) (lf 1695823) (lf 1695823)) (lf 3490079) (lf 15301640220))))))
set_option maxRecDepth 524288 in
private def p21171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c36086b30cc212522e7c5310b9d346e0218d1a99a7010c6694d17885e345a687c5371a1d338e1208ce2874301241d04c8b848a322a63ec56118f9315e10d8c5681ff00d407f4207808e081a1d1c04907450e7e024839e874b01241d241fb806e07ea052c0330149028e01980a2820b00d40824101806a040205cc043017102f602180bc988300d46204113808a044a05dc043017502d602180b4816f010c05b40a78066029a081c0350205041e01a810683f300dc0fc41ff806e07fa0fec03703f90e3e01c838e872300e41c8439380720e4a68ec0431a39340629c8d008b8b1714007408d816a022c046851a9a47016407c85e70bad2d9e5b38b8903162bc2690ca1312060ab44674d1f8aa2137268ec0d70812346e04680b6853f010c023829e978f14ac0f6825a95f72bec1438bc699e72dac0b68ac0922715642a8891287bf00841ef8cf29a3304e40ee4d178aba0f4c20d4d15941a0e6c4f44b37966e2b6c2008b349a27005400b81629a2321dc4fd81c5100d343e2ae842f0afd34362ca85270b5d183e34a860e9a170f446064d098aba10d420e4c1d84723072683cb1d156a05c45b04bb583da2ed2682c55d086a15fa681c453091d192634a86488b6b16d4625c6af0d7b1afc35e4ab1954e2ac40b88b5a954f05ac0bb8aa68c4b312c3124d01806600dc15d824104f5183633c86a90c1933fe28b857e8c5318a42c54cf580b233d404e4cfd8aba10d42bc4cfb8abe091c1b682a48cf71a5433d45d98d42176402c4cf990a20d8c42e4ce780b2339c0f74ced8cf21aa435a412d825a01da2f6c6ab0bd926b61cd89ac8d3704dc676465d8d661a6c2c545e78d5a179a0e7c65d039d33de02c809919eb33bc2eb4c5b8c0a073a2f1cc5b0bc533ce1d1841e8883110403b4cf194360d8c481469d8d521a742c5465d8cba1a843024c7988ce31e426d4cef8d5a178a676c0df00ed33ae070807699d3193422f4ce78c12175a333c453091e199c33981678c5a1b1c19085090b8505960b3801d02c93396137835899c70aec2af82a099c330342cb8cdf8a0616b266ec321092a18be31786390cd119663548658988f05246234cdb8c7218ba341c6950d051af635e85bc99b330ec3574cd781c6113403a82ca99ab15442dd4cd381aa02da668c39b09b532ee3108cba986f14c404b8c36999f025c1c583ea999b10bc20c4ccb8c0217d635585f48bb7176c02c4cc981562bfa311c66b0c45331e0878076997f152c65f45d38ba616ea656c54b0b7531c62af857e8d0f1a1c28646b18a720f7465645cd8b9a1ac22e9c6bd0d82174c2e686af0cc231c4662c5030b6532061e7852d1901330e123851a87b30f6428d4cc18166106a65fc6210b7532f61228c728cbf1afc32f4cbb892232e628385ba996f092c0af8330996b155c2e046718aba002a310c6bd0d82174c2e686af0cc232d22e8c5d10ce10c3e02c8621061d32d6248848f0a0616142d64cb381da058a0abc24b02ae32c61b7833289070dbc196447f88fe01cc2414caf815e0b02163c22905810b0e163806d058532b62ae851a99570f7c1ed8028995315442de4ca787a6320a652c5971289328e63285b2843f087c10d84d08d0b174c342850c994316d428686af0d7e1a1264fc5d10ccd327664b85ad19371abc64cc5d30d7a30aa64bc3d10aae16142dd8c9588921232649c6b30cc13246048815d07c200a21ecc3d907aa00a2647c5bb089311243304c8d804a058a645c3510a8609e2644c6810d85191634a8644990f149421283cd012e0fa2642c56f0d1f1ac4359868e8d1b076c3464c838a8a002a640c6c10b9a198435e85d30d5e16b42c2848c98ff152c2de4c7d8166091c1b882a098cb319435e46818d521a0263dc39b09bd31e634186950cb531de06d82c898eb143433286950d0d31ce1b7832a986730cc2e14c71891a16142d84c6f889e119a636c48d07d231ae32f86bf0c8131a609d831498cf197c632c6bf0d5d318e05e80bb003a01ac08946218c42176e34585da87430de41d04c61806e086c0f181fc98bf037c0ee4c5d8bce316e356860298b303140e5414d800600140a64c5783c607ea62ac0470482090c103400b848a146a000c00b000209440f740ff81d603fa629c2410a8a0f5c28d4c51826e0752627c049077a01da626cbab0ad62e8a050c0330141182635686089897174c35785b49893189431685d30ba21abc333848f0922161428185b4988f0c8c2c484928b9f07b41a185ce988b14ec2dc4c438d5e1a662e986990b1518a634e86a90c51310607481048c87307c2e145cf8716166c04b84cb0cf2173c306864304c2142c1f54c3f80d6120261ec44f08de119a0acc561083d05560aa8159005130ee35f86249873309425844498b9a1b02221c44300de112261bc423079a0fa2130c53104c130d60fb827a9867307c1904c198b3a14ac60c4c318cbe11441c585d30c9a1172617c46f096130b60f482a704b530ae2ab85ba98530d940a08c27867a08cc1904c2583b619b2611c5990a5e0d142d74c21863e307e36086278d66189a130c09704c13076166831c9837091c1954c1983da132a60bc4230961305619085050b5d304e1e184fc9823197c33085d30b9a1abc3608c0f8b5a14042dd4c0d88a212320edc6bf0d7907660ec806b03b513e60358071059513de27b807509f1) (ReplayFast.packedGroup 6 0x39560ad84828c27031c159809919de184a729c6850c15352e0e98d4a9ca319ec33246478c8e19f26c2c3c3072501562908d8500a9355636286c30cf623be31d84c90b4a07a46aa40558a4201542d985ad0682165c47740558a42015419a85b29c9f0bd417781330201015629085b30c620d2447388af0a42152c122832b06be16f4362864b00aa13842b782a711fa07dc29f827880ab01540fb88fc80ab015447e4e4d89da131a335c66b0d491a5e30886969c97166419d85ae9c9330942dd4da78a7e369a723c5970b59391604080d10142028c71180b51c870f4c2b08e349c83034c0d181d49c7f04bc08940fd81ca03f223ec50f0a2a0ff21f8c3fb07e2146a0e7c2490661015e098810080ab14fc268405380ae015402981cf08f9107629984fa882f105c20e4e3d895e30226f7c0711bdd38ee09b81dc9c730ef41d24e3780de077271ac5451b8938ce09c84869c6315ac6054e2f81d20402642c521190938b61158dd69c57103405c400981f2002404c4e2981d60402713c4cd0721389604180a28bc317d42f04e238102034405b4e218ca21b142de4e1f8b7a0c7660f831c9c3b03740514e1b87ba126270cc22103f9321664285ac9c2f088c0fd49458b3616742c789449c2b18a460e4e1399da131a708c46f08e6275a707c453089e296a706ce0d12b6167c5344e0d8b22164c4a34d718b3235c2349c3b70d25382e31d86c29c130a4406a82c09c0f0d1c3ea4e058692380e29785b29c0304d40834dff848a0cba0c2c097030937f623780f71bf7113c22f4df981b2029a6fbc0d3017517be07c85e70bdd37d61a785b90a260cc26f9c58d0b6137c61a48d398b2e34e26dec5291b7937be03582c89bdb0db412383329bd70f3c1f54de981ee11826f3c65f0bed37962a183510b71378e29685b29bc30d944b74ddf866a07a41724dd3993e1b1c6e94ddd812e03dc0c14ddb80d604026ecc3390cc1375e1e484fe9bab07b42ce84c89ba70d942df4dd186ce37326e7c33b183937362ac85c09b97165c2d84dc9848209f26e3c24105413716120851a9b87052c1914dc1828636fe228848e9b7b0e2c2654dbb83ee0bd26dcc3d10ab6101a6dbc1c5100536d6655851a9b6716b463285be8c9f193c3604db18a7a133a6d7c52f0b59199e0a486669ac316646b04c49868231243304dad88e211a26d5c47108b936a62968d3a9b4f07dc268469b8ab61a6a6d2c24b065d28861e883cf144118c61a385990b6117a631885e901f129962c6859714c9368e03a8071091136862c68d2e9b3f146413e4a5388a611445294d9d87a202ac2ad84049b3701ac2264d9982820c7a6cbc32702c9119e22784669b2b07dc6c9c53f09ad364616683229b1f113c22e42d78c6e18ec34e845f05ae169a6c6c6c70b7d362e2c68d7a9b131b042e685ac9b0f149c6c2c5950b59360e122832a9b030214050466f88a219ba6bfc5fb030135f62cb846f0cda12ca6bdcc11091a140c28385ad1af331942dd4cb98b3e1a72337c59719c2304424686c1197119b6337866d0b9a076c6074d7783b632e42464d75993e123a6b9cc650b5d35c607b834708c216bc6b7c6550d7112c6697842309621ae26b6c6450ca535ae0a08d289ad3163c22984711aa12d560c48b549acf18bc3304d6581da044a6b1c45b167d35861a385ae9abf165c6974d5d838a2ea2233c47108cd106604684189ab733442d1863d0d45356632e86c09aaf091c1524d55860e0bba2c5cc9f0b15354e29d84ce9aa30e2c3594d4f811202d26a6c5cd0d492a9e1e68aa69a9710dc25f4d498b1e13942d24d4788ce196433145dd8bba175a6a2c3650c8619826a1c0890179350627286a98a521aa2359c6b30d1134fe0fb82ee9a7b1b0464986888d2b1a546054d3b98ce16ba69cc52f0b5d338664985cd19c134de0448cd29a6b022405b4d3381da0582698c45d0caa19f2697c52d0b5934a611c8d289a5b11c46044d2b8a5a311c63385ac9a530d042d78d2799b20c8267ac0d70175328632486648a8315042dc4c6388e63022258c5d10961311e2298c0d879e1232553c2390682328235fc3d109191ace22e86ad8c6e198a355c59108f2168a15ac5d70bba0ad2354c38b098d1a9e23985a2864b08e419246a1845213f234fc0d501751a6e1178650882f145420b469597c21684604469386f20e8a345c4710b451a261e78c0c8d0f00ac67a408d808602321efc01507bd19fe1e78c468cf305e45534677844e1a6a339c04518c50006107800081f300b407c41ef805e07ba1c6c031071902660158098813700ac04d409d80560272086c03d021903f601680fc81f700b407d439d80820e72327c6b30c9d19ae35986768c7b1afc33f400f8d16003a30ac68b0c29172635085c88c731a8431e45e98d4217a2308c6390c2117f631c85fc8cab19cc32a46478ce6191a2ffc6730bfd17ee33985fa8ca31a54343464b8d2a1a4a1bbc6a906ed18ee35486a68c371aa430d46378d52194231ac6a90cf1185e31b864a8bbf19ac31a45dd8cd6185a2e3c6ad0b8d171635585c48b171a7c2c5450d8d1214321bbc63b06ed01662ef80588baf177402c45d58bae01622e5c5d500b1003e2e5800e8b93172400745c78b8e003a692c38b0a52166c1f5809304fe07a42654c3386c615640a48239186519861b2814b063e1624190850b0a12)) (q (ReplayFast.packedGroup 6 0x52444d4f6189c2369a7afc47108bd3d76116865087df0f041c7437b84820dec2a282411b2a07dc1f7437b8a7e36541bd8f5888f700dc019827680b311ec02c4f5b804200940b04f599b2a369c1e1838e9eaf0d7460d4f55869a3cb27a9cea318a13d4604b853104bd3d3e038806b05813d36298865095eb2d440c78af49e9709141a683309e930d346c14f4788a23d161e884949e87139c2b7432f848e0cba544c4ed15113cd62cd838b1e6a3d062288f3c9bdf37bc7914f3f8cf619146924f3d879e124a79dc08501453ce624d81629e6f0d4465e4f359ca2132a799c3d319810dee1bd851a9e63036c05344c78b36147c276845107160f3c2638e5109253cbe2a7856e9e5b0db460d442b88562e2a646cf131e2a0e3a5b4c02119192d661b88c1a8c2f2d640ba8aae88572aec0b68b6880b3016430b842a9e5701bc03981d49e5311c42d34f27853a0a6c2b08d348833145c28c84189e4b13e4791c0df03a93c8622884929e3f09f47628dc69e3b011402181bc9cf33b2c26783bd1cf1038e07182ca99a70a7466982a49e37394c1994f1989fa134273cce7909fa133a78bc485025e04ec1824f159e2601d41e181f909a1304e2688c1309ad0876038821d02020bca6adc5911ab53c4e26b8e7903f13c4615d8c7c872314dc2ae83d31a2e1054040839107f933062b08cc08cff091c1b883328a1b0f3c286865119b6199433f4c958b76114c64a4f0f993e1242786cac716e63aae04180a49c2f3aac07582f51c2e0bc2755ce4f03f601c41118eaa9e1714e42bf408b9a8602f4045833081d303a40894f09854e160265dc5270b2a1322641c3d719051a160a18cba8c17157420d41cf9ca6073a115c22b09fd098629481ed045e0d0c342860b04c1393612085390a3519c629c83dd0ce106762ac80ab033a170a70cc5451c9a386413e4e53803e008c0b14933855a08bc729825e8c2324fc1e789328883382c63f4345868a08bc1568c23178e184435d443f887e110266cce4b19b2373a6ccc2cd067236622f5c05f0bd531b61e78c6c9b1f165c6c74eb582323ad2359c4510d6535462cd8d5099d701146754e07868a381a75dc3c109092ece28f8bb299a3154c668408181023aea1dbc1311c5100ee01d8afe87230edc1c84ea581a23a921d0c3b70741315e01b8c569e0f158405982a487df38d41f7827a9e0b336c35d85b09e0705242484f0186a616e277fc62f06453bf622485c29df708840fc4ef981ba029a77bc5611a9d18e603a806f0582157c16545d98aba0b221c6c5110835001e01886390bb2001c1c64ef581b63b72779c0d51a9d3bc628b8519083d389e07081dc8c2b03741fb8e24804f07ec0138e268c0f0dec1c740918c2a181a047c091011e146a777c55d07a614dc28d4ceb825633aa776c53707a6345c775c28d1dd303540464ee7879a0f9a772c68f0ae10a8e09881d485370a8c28b829a9dc31adc33d84ca833b3b840ce4ee381a634d2770c5ff0d8d3b7e06c8edd810602826adc4711ab5300e2908e4a97fb16342c14afd95fa300c2008bfc9db71a4c20b4ed9871e3b2c1bd84149d2301c47484ed78a7a134276ac3b9081a0e7a673c18703a90a0606e8ce684ef09dc28982809da7068c7224ed1877a0e8a767c13b1d9b0f242424c5d81b2028a07cc0f918ba072a765c379076e0e3a04dc0c907ca026a764c22b00ed3b1e0d08d649d8b020406880a28e0706b475e46ff8e061bfc03b4ec381d63aca760c013002e01da043c011002a01da004ccef0011021604280870a35389e1e18e269cfb086c73e40fb805a04841d980fa9d7f06c46a74ebd825e359275dc0d101413ae601980d900ed1026204840f0a353ade2c685ae851b0a3414a851a84c7009c103425984b2141413145d78bae188e311830c9d6b08441864eb3826a040261fc06f187d2a4e115822309a119e633c8a9302de2a6a13cc27904fe036c05145eb8086016c15282c88bb7045c072810c801b00340f740fb8bb617ac07d4eb181a2020405a4eaf806e00cc13f4ead80f60262755c10105e138de0398e369c5f04a47174ce787ee028a0efc1df19cd179e0998e288013179c0044ea981aa0a441644ea7802a016c0514ea5810202e2751c06d00d60c52740c0cb1d0127fe27389fe835304ac0d481d49d4304c40834e9f89c6284274ec4e314153a6e07581049d33247c493838b12353a5e61d86189b6f36dc43946cd8d5a117a365c6cb0d9a01da74ac133020d3a4e0e288669d03176474045dd8bba0aca748c06d03b93a3e3348cdb063d3a361e884909d17143c28982a09d1314fc2674e87825e3a161dd84848f6f168426287b687230de41c84e8387ba106a740c605039939fe56e82dd15e539f60f181f89cf709241954e7989ae08942674e4d8a8a09fa5ecc13501fd2ece2c78e4c84a72b145d9825317b1392623c8e49096539de0698d4e8aef15dc2ba851a837f011402181be9ce339c41984e7582b639ce1998e718a321262737c453092939b629a8e6b869e16e26bdc4531af539a624a8e67993e36a63638c2a9ae736a462345839ae616ea2c0c5830a1e1602732c537087615e2731cc670925356e2a684e71ab518f631e86ae9cc31adc325856c98b7176462d4e5f8a7e09f272ec4ed0b45358e5fc8d631811396e0ed8cd49cb30f7420a466b8cd6132272bc2210581) (q (ReplayFast.packedGroup 6 0xf743055005879a4012487c54b0ab2243a831ccad1c163972830ccd5141537ee2378dfaa0bf0d841904d25879e155c6858d250cc9093e285824ea0bb0d94190505b9a76342a82cc245069a31ca82bc4fb0b01414e2279052a0ab11441c58460a0a711bc22e45f98c8a17e2828c3410b69229627188a4a09f138c668504d81ce03e608e80f8982b189c2e68c14a09715642dd504987ae1262823c55906c6312c78d5045808200fc26f4d4d9a9a357a1e3cffd0a720aec101857b0afe0f1c27d50438a6e330a820c52d17f940fe1ca820109bd40f606980b49dfb3bf4681503b87a240b2541c4e709c62a0a1f5c96b12c635444af424f849e0faa16ac2d5195940e63448e511b7934ce0448d32a06f0eec1d14c81811205822dfcc810b7d40d606f82caa0671634818c5211b653b261e38ec8a05f2bfc0c78b56a05b155c64a4ee98a963252670c3dd02b131b6298809718d91b3668580f708a21b322e0c5c119c21b02104cc651abd077e10481de8bb3035477485d9017540ae09880fea053008400f8c8c8c8f1aa41c5864689a713842695027827e131a812c0a51d56092c1985023803a01ac081501588a61afa800ccbb19da361a7e0c537202919461e786509f730d94800452b8a563f0278dc5971f7109261248f1a8c1710d43054dbd8b3636f27cdc5371f351aa62cd86a89bab14ac6ea4d558b1e355216bc59305ad408603684fea03f0e2c6c748b586720cf445a437b8abe0aec1bd501d86720cf44988a1b20373c04468501992463c0446150179252283478088c8a02b10ec2bf501381021a4c7cd442f885e1052805c07320154046020803d08d5403e29d8f829ebf14ec7af500d80d611120acc0b302b1238e53f88e31b4e255a805c06b088d40261c084e11aa5401e50384ed14293c3604b8f0c9b6b15746da50058a52156411c86509cbb163c72e4d3d9a7a170a7d1cfa319693c7e1208f1e9e03150c7805003900e05244fa50018cc23ffe60f85be9ffb09042af82bb05393fee04b853107d13fe62738cd09fef0aec7fac5351a093fce0a48f3c9fe30c5c1aa490d8ab224326bfcd7f0c593fbe0ba8ab4921b155c4864fed88da12fa72fc2451cbd3e0e2c88f829cf339e420b4feb86863fa611782ad1ea136e60558db89f6b09141604dc58ac2371244bc149112d343e2ae8d0e9e0b050c78285ba9be337c40a18fb49b5b16446d64fe78a4216b2727c2f501d6393a7f2c02302c13f8e1a7832b0a2639aa7f0c2331e9b0f347a64d418b2235027efcc8f1a053f7622f82e58b420b927edcd590b750e4621783909fb308cc2928650978f0d7c63f460d8a3e0ab46ea860d178d3e0e2278f829faf020c62e4f098aae1a6274bc2cd046607b41918e9705c50fb604b838b0a5619ec322860f0d520fb47a884e108423c222d4c3070b51387e1668ce986c6156411c8e1e9843023c0b0469982820d9461085bc88b3164422784710d3233a216ac4ed0a3e164436286c308b219ec31d84c905aa16927eac5591f593f4e34e8fd18cc612327e7c45f0d5a123222cc4ed0b221b14361867b0c76116434e42a181661584660851905413f3662b83049f7711442c882cd02920ce47dd84930a1618a41914fcb816606f27e4c51704f9101621084049f8f1ad431b845e93bf11fc69689de9f8b3cb4721835c9f8714e413e4fc189ca375226fc55109bd337e64985cd19be3c827dfc3631b993ef635c86309a4f349c2d84fbb859a16442c54fb9868216c27dbc33f1a713bb619d8eec9c970b346218e4a9f6b319c6df4f199876370a78ac1f91e2a3c627d9c0d3016d3ec604b8ac09f5f3be4798857e825300dc01a82f481d304a40744f5d814a3aac1258cb09a4b191433d85291eba34927d6cc8f0d113616059829a877f36141c983bf0af13eae06c8e3a9f5302cc68b4fa78436081a7d2c54b0a4216d2629c55f18a53e8e22486be9e0b11246df43d9808e14dc2af8ded048e08140a983d89ddb3c1460e4cc38abe330a726c55f1c99343e7768d0e9f43052466e4f8f9f1e0cca7cfc3290a353e763178dbe9b570e046d54f9b885e3e661e983fc8bdf039408b85ee954305f45504f9786a2360a68ccc3f1a3137162a18dc487830f041c94f958a76135a7afc039006e135a698c591071634c47b44d5188a235426d6c44f1ebd32462278dac985b334c1028c908afb091c2af82bb053e34041b68ded053a08146488e4c89a314cc2be8c2d09a13e0e238868b1f0611727c9c0850149133e29984ce9f230dbc73a4f8f848a0d727c6c14909253e2e2cb844f0d393e260a58141107d3b9e1c58ee69f0f158420d4f8582b632c27c1c4e10702133a799c42d1e653e066d38358954f14b42ad8aa69e8f05247a34bb383ee0d6222cc5a308b22eca7a1c5491e853dfe09f8dec9efb078c1034f7b8a92139c26e45ef8bde04327bcc02d006211827bbc4e70b49331e29e84d28be30f7466045678716166c1e785230cf6191432886a90ace0f9a0dcc10f0279003e00785f0815b06ec0dc80ad198d191e3238dea9eeb154c3284f738cbe3d02345c5910d153dc6249850b06413ca62c88f289edf113c6d54f6d8a160c8a7b5c56107ba146a7b4c38b17653d9e0a48f409ecb17f40bf4f638ac2105234bc6970ae1379e7a08de70305177e2ef85f29dff3bfc7a0427983ee3d6401082789137) (ReplayFast.packedGroup 6 0x134c290871900260d8c39140138e1a004a395c0f71b591c363a28d5f0d5e30ec386871989a6148409483350e760c761b1831c8027134c290873f06c60c7466c833500251c2e38584d30a42004438c874506c60c7466c833502521cb2391ccd90e4d1c4675782450e750c7611c831c89a7134c865470f8b2e416a269c77709a61c2a386c73b0e121c9a385c01120dd134e269812920f20d3436ec335060e1b5e3be87051a721ad431d8f290ec5134e3be872709a6357c61187050dba091475783351b95134e01b80390d6a1abc31d81db0ec61b5c345853309a51b5e01980390eae1dc47cd866f0ea61dac36b86710e091c261b18dce8dbb14dc29c87088db731947f346d787161b5a26bc037007214f426b46d98a9615ba36bcc2319da3062365c531199d0b662ca8d2e80231e2400886af03b601a666a877280230044034852f0efa16342d783351e5a04a439140698e0a34043bb82410f1200443be854b0a4201a4757833517f901a686580110efa151429f87711ed21d4a032c54b0a42160a008c77d0f020b64008806500c6019c03486cb0e4e422c3a98705093e431c3b586d11f761cea365c7811ebe0b64008812906a61c2c38486cb0e1d0b663c08011219a0b6401ac1ed00ca018c01a803700ce01a484586d101ee2c7a16cc77d05b204a439342d98ea61b5c36c8727069e163c3c4803300720b6483c9063060e1d2c2d38f9b0d4632643a046d98e5a0d3c3a246d7849a0194031806700d23fc484586cba0f20c1c2c78789006600e416c90630b4e1ddc3518f9b03b61d5a16cc4a120cd004e094872a80231b74034801100ca019c031908a80233d7c38880110026164416c806700d21c4400880131ebe00d401c86cb0e5e1ebc07b85cf07161c3468087b109fe2cc2365cf5f0d12198c31b86cb0e6203dc6d687a88d971a2433186370cca19ec2c88d4120aa03dc39942d980ca018c03380690db21b5c365838b08a21a2481c86630c6e1a7416c846080273d7c3da87350f66166c1c584510d12198c31b846101ee1b6a008c129069e004c00881691ebe1b443b8838b006a00cc01c8b33159a05c45be471180ca01a424e84890e211b763d086dd08da1c4601a80391ac51b7686987a10f82164436e8789006e00e468087bb195a418c36187b90c7614fc26985a28dbb1b7438850d380662b5a36ec0970db91c8e61185af067e1c8a3abcc2b0ead301e1e78c9497f72b645fd83e5180d40060f69000982f305c612cc2518551ec63d884ed0f5d434629984d6976309545d84e978a4216ca5a4c19516913a3e747848e962f0d0c0a48e9695372a6c58b816d16112c9e0918b269de302cc7788f06a19f0e6c63750cd9ebe1dc2865c06500c6019c034908aa18f0d448634d4d9a9a1a2a864c38b1831431e12085431d5d073602380430a321454152409181220732862c1530cfd41264828ebf86ca23aa133c2671b01178e255904909490c3630f830c8567035475f409d8bc60272048c0910565430e07081d4a18301740ee4ec782563b1a0ebc0d903ad42fe1fb84aa890f04d41e28486a17b04c471350bb87ee128a85cc07b018e026275fc2911d7d42de0698c50a16b04dc7914e9f835a353a691c0e51a4513962728e9e8d1f15bc3479080a16701c40ea4f8981a60a8a44dcf8911361f4a858d0b1068e0ce44cf50b190960cec3f850a7a14e2852857c13718bd3b8629385951dc2361a74ac2e91d2941c64ba9071143542b604380a0a15704ac0ea50a98a92153452550a7920a0ab446850a589720762851c3c50895297652e89f8880b157c202460d845e1832850c0f7126129ae4ae884b01ee29aa2bdc5130a2e15ea453c4e7114d29764ef8a5ca13f0f3c1e889a0993b148464e509d8126060a464ccd51191426e47c82ad118542661ae8c729f1f3e3c196438d8a1e0e3276cc35d1e590f0e1e18ed89daf138476b4d8b88a6362a84bc42d082d42566028c0108022bfa849ccd512d94246030805d090133362ae804900860f4c666508f87a23252657ccc1195d42361dd83c508290ee666083b902b1101629c82bb19c615fc0548404833b0d9c0ce446588ca2d5a845c75d0ebe01da844c0a3014e14e4042424b84960cca6bfc33d012e35fc613508781ee2a72842c3391f71420e1e78490a0bf0cfc1198363063b156418e4e5b8a5e0d242d74ca19cb61aba203c3d1202a32842034da5816a353c6d24af983162be27a2c4531e891a5e291854f055a1a5c7a843b987720e8a6c8c2a7053532e62288cb88b7b0ce40a48d908b6b08e482f431d8b6a16f42c3831ca07f056481f8f06a10314842d7507f867e14bc119862d0d7205242d785870645410e29485950b5d0f561ea904298f7154c63d437f87c20dfa83ec59f01ee0b8a6ddce9b0661190e0ed8c7e8bcf0d347a58dbb0bce34fa192c58906c6190c192507b86ca170a83cc037006a0bca10ec21b043910be1e9842ea0ef13b42728a08a0eb126c43141df807e077a839c67b197541b683686a8a0e30d044044d6b86c235aa771cbe7174e05ec56a41c383463b8a0c0c4ed0a9e0ab46424095838602540c0506f8e761c4c82386d09b1f11c41c58d5f1ade363a7b4cf6920db33b46af46238aba10522f9c6230be535de32f8d76a0d711fc60450699cce342a833c47913bd23b62ab855911d9419624d89b28c17)))) (q (q (ReplayFast.packedGroup 6 0xde1888036842317b42ed410d9782082c5eb400d84223ad430e861f0bda1824006810c8be7045c2f985da8f5311443d44679953605ec33c4ab1812e37aa54ac17302ea2a5254dcab1153532960b6816b153d2b7e0c48ade95d71f843e2814b0ff5225e5af889715d5328e42a8925038a1f6a0d5c1ab1bed1ebe3d78fda82d305a41bf80289917114c6a390149913148c325864507ce40242b64c678b3e37a229ec13701c214f229fc2410a7e146a61ccdbf18ce34e25a4c52f20bd07960f281f8962b048409281271629044600e81110169264e1fc8e24912f062c5a446d7884a31b2191c2cd0dae0c8a42fc46f187232b2007c00f02190c8e0a483230c5e340a41bc3cf02cd1fb644d88608f9f1fb43e7889710bd1fb641b87ed0286264a41bc141029620da63cca9f1df22ce2627c0970a4a08cc1e78f670ad31994322860f07d23d442b48fd89863052c7ce8dc2985b2cfc0b58ba8984707146e081431eca19a23b5c76b0d823352382c1230e09059e0a483391e1e059a60cc59b18623d025d8cbe505be2eda2a0c54109452afe0be817b16352ade21b843100ed095e288850f0086012420f42538b36167c4aa425184a62adc1288257157d2ade5d88ab6965338f46024ac5958a2ca40bb8b9497430e2c33286630c8a18dc6f5817d0e4d2e0664f8dbe96fb2dac5c0856b17092cc619e8b30967705247ef462988a218a2043c0871d8205a2599c11f024e2cea598c2330a62143258fc1431bcd0a5e14b8d1d0a351cfe07b873e8ed7189c64981491e06123c285876a962f15747414acd8672387a366c59f0d99298624b816293bf2d5c4a9c2f717c1251621a84be8d0308e41b1832088c71a0431d869d09b6118c2d148ef8b1e18d44774933868603dc04b8de68d2f08bc34b48fb80e6366a1dcc3b90f830dcc28c8753040a3c1a36dc6db19591eee6bb86ae8f73080468f47b5928a254c2cf8a608f67089c11182768c8f1ecc24e864711f11ece47d890520c611e447a464791ea191c83390631209191e2608647094223c2323c8fd11ea13b426386a90c8e19f432a872702e21f623d8c3cf1dd11ebe2838fd28d7726bc15688f0839b091c6f6836d039a1aea3d4cd751b19162611082ee82cf05240b3431f8b120c7a372c1490dc91e861e78e631a5d1e7610d8f7c8f330ab47974789814a029c00e8dda8f0314846518cac8bf317e40c147638a6237aa018c02b006237ac6b6876283a738bc17941d183a2074c03b477d99a2322461547778aa20e6c63c477388a2162c6854771805e00c42ce84ca8ed71624191476388a23de23aec5b318ce4052008c0111b690556008815487b300441ec40ad802202b221fc011087d1d5e0088cea8cef004433b4753802232aa3a5c011189d00a6008802880ef004403b47458ab23bf23a0c32706ad1c362a7870c8e7f167458b41818b1a06020efc02f03bd1cee2948ee6849f1414127473586824072399c5971ad50a8e21282a28e630d9c75f43258ab20c92397c55720f51cb62c88f6e8e4f166c82a46478a52191a391c59719bd1c662948f348927035c2494713807a2d5a388c1a31ced0fb62cd83ec8e1b149449944198a26106213cc53f04f11c2e2cc8eec8bd7011c2f54705842a3a0237bc26d1de91bae5d48bf303262bfa269c4d306920d1c45846e58682349a36ec9f913be273a36bc50b08a232e47e846d18b3e37f235dc01102be14541ee8c2c8b6b05042da44018092010c5d08aeb08022e7a351c6891ca21aa22d0cc65195915be179835c8a7b004476444d795862b642d08ad489a7381c3ed4493881a02da23dc06f00da13f21fec0b30ac20dc46ab437d8b1a0d162cc8ca485470f342a6840284b7038415141fd8a4a08bc156825a825b008401281688253035c715406981063ce471240678c5a336c64f86bb198a124a031c54304ee09f40f281fc80730df476840378022011409640358b2e34ec790401180221e22019c55d086a3962009c36304723e82008c77d00d21b14325801100c6019c00982c9068a3d7c3868559006e1ddc3b8851f09da15bc1568705006611ec64587270e760cd470f401380261e047af87710e1a156401a872702520d3c39d83630d7a1a8c3be9079060e35243b940359ebe1dc401a801300721e0429a83fd0e221c121fec70d007204a439382cd19d20ce43684039802600e43c0434580261e0201cc0390e0a0d4419a873b0e4e387c386403986a61c12019c01100c6019c1a982c908f5004e386870b09a6159400986dd006604a483c8335060e1b5c3ae40338026135c269854b0e260ab464284e10dca0d1401980390dd619bc3d74039806e00e466340338e26134c37283450a42152c156801309ae1c2c7f386b70c9615c421086db006600e41eb83fd0a2614f47c28dd10ded1b9626985210a961c4c156801309ae1c2c7f386b70c9615c421086db006600e438c872f07ae0ff42898dd11f0a1b9238cc66f0e591c4e269856500261c2c36e870489af165c2ca84d70f311bae39683450f311b760088063006600dc0338545048a0b2413d401380261bac3a9401380261c4c865835f025241e47a486dc8dd71b4439384d30e1a1c4c1b390cb1abe1adc3078feb0dd6004c8658705048a3e14337876a8e27134c38990308c87190c35747138b1a165c3ce470d80221c4a009c0110e26) (q (ReplayFast.packedGroup 6 0x38f24c0c44919590a8e36e897b12e629f415185bb12fb1b046498c428547271c61586c50c9228341cd82a320c925ee4bd897d142216346bd8a4314ee30ac1cd86c30cb2119c52c497d94fa25f429083411d1525ee36e8b8b12da25ec4c08a1118560e6c361865908ce262a4bdc96d12c230ac1cd877d0d8a139c32482a3093625ea75ac49b14393abe01a8a569d3b3e041784c43938e38f44fa497d92de152c2dd897d0d82324c80a896697170d045c585210a962ff42c189d70b0e310a5c5c9d51716270a747c3410a42152c745cb3b17fa27ca725c5970b3224e202ac3410a4231fc18e86c10b9a015234ec6b508a61a724bfc4531c9638f24bec97d0cde25fa6b7cd6f1b593a0e07b84588c7b3fe431e8eb68d273e6c349842e863f0c7c7b84e7788a639dc35f4e81827e3e3a73bcc9f1f7939a61e88c75202918361a1860c9cc716646bd4e61848a3e1272cc4531ca3162c6814e4b859a164c2c54e3d82923d12718c4531fe514de29b8d17202610ba715c5270b0531ee1008c7a9bff139c3474dc78a4216342a5858299e716647254c438b2e113c6218f1a98e3091c7da4c2d8abe0aec7854b2b96562e5c0b58b72983f33cc5c64bbd86a237fa15bc0b3056d1a063408cb4856f158415b8dc697333b0c6db4b25985a2e0a55fca9f15891a0660f868095672c945c64a9f957e2a7c5594aaf837a022406a81ad155e02e21edc3db1981145628885150af12e2e6158c651e352d767458c7087f708642f94085810a2e2c053408587f60212576c20d042a2ef2060c0c301822bb259cce971b96223a574c87b140241dc50847b394263b84500459584460c12214c07300d6112a211c429084513c63d9827705d60c521c4cb291751053e27883890b2900160018005029d2b8e5718ae917312c0659c8ba895d32b8c5ae819915d101fe03d807f1521049e20a8ef7082d046e08d8121024e2c025bac36512bd124e2498af980423b52572cae5031a2be2572cb7703262b9257bcb6115da06645ce4ae395c62dd40c58af695c706340c98ae29c3f2fcc0c88b569aab13b46aa4e1383e20bba0f2c3d11cd1031673e81e51e0d0276062809c923342c448c834112b938462b0853e81bb03747124e0780de4082108c2110c0137f61b387d89b6716346d94de9918e0e2c45d47af859a1eba6edc54b1fbd11e670889cb08f2279a6e7c339123937164fd87fd124b0d1c49244d38b2e160a21ec4d3100e233c1a1892e867f0cfc66288b7069225ca19fc7e10faa0cfc4034439887a10e403b4dc380e64032462c9fb118a0d243fe4dc18a2214542bf4db7967e2b5c0bb8ba89b6b38bc6524bd397062b5c0b88b3e96070f1482b47af88a21eba26ccc01181613645e948a191422c0a6cfc55d083d0f161e483c50b01366e0218049082d0afe2288fce857b0af415f80769b1b157c1ba4d779ab2335264bcc97193616c26bac0f7167d35ae6db8ba89a3725bc1b188fe9117149c3874883803e3f92211c8830846222a146cd1b05190a5614a869e9aaf148418e4b39831a2fca57dc5211dca3a5a578cafb050a0a245784ae19672065c0cc8ae096732b9c0cd8b44964b2ce45924d4987a6346a66fc14b19bd1be638090450df132168178ba897130c9c3754b4d8b1a3212383c11d0e0d165629385948f3314943cc40fd822e03f2217c55d085d0f1e2af83c696470d9482840ad86e602b20c7cb89169a063c5784731a0921cc41b08974810b02145914d47831a1f1269dc5b30b2e3f1a5dcc0e108950b7659f8be105ba2ee2591cb23014134e66028e3117bd079e28c81e70ea5349e1b98e8a9a3f388c7588ec501020f4c6e2468d98fe1a3436c42b785720adc03b4d019a022ea2683c0d71a9d34065c1818916ad33b684a886499d70d641ab827305e532ae6558aba99bf11447474cd98362350a54fc179153d333e25b8442998f10943fa4ca59a0e329455581771621331619e8341119d2bd657a8b9699572f5c0bb8bc08187030c0628a90967305dc5604ad197462b440bb8b3898b305ac0bc8b7296471514134851a96272aec5be8b1302d62c8a5aac54504f92d2e5aa8b611696065c5ce4c4d803a02da5ebcac115b215ac5684b5596aa2de40c88b4496ab06345aa4bc1964a2d042b58b389717028c13a808495bf09bc7984897912e2b7c573818f16892b7e0c58ade96472c942b58b4096272df455d816b16712aee6268b8c955f0a3c1824a99955e2aec54c817b16452abe5c58aaf02fa2c4a55dc17702f22aea0d7c1af1d792d6e21387f4960b0c9c1ac48898faa0ab43ec4881885222042128888952b01d454a4aa180de01ac2424a9b879213f454ac071090919e633c8a9b152a2a845824b2790ba0d0443b496990ba07144b4409d813a3162544c339068e25ca187c123061d2a0e2888d9e8a1f143c7e443bb87760e922f2c2110bc919ae28f858f0cd6397247ec64711f9187e30f88cc94fb152c85448a58a42398445249ff95062a2453e48a58b324202440c429110121ee43d89ff140522860c88b2c90a32144156884c913f229445084e7113d229627688a490f713b474e4715832e2d6a1edc41707b60e8a383cb15164d10a6214842710f507ee0fd82f281a3010c06880768d1f14842c6868e8b2b34342ca8e128c3f0ab4480461d8e2a0ab43834613823a072a2f6c2890c25) (ReplayFast.packedGroup 6 0x3c2ac8363196a199c56686c5129e28a47808fe111bd05161b18239054605145118a51079a05241928cdc828b0d8c33389cc81eb0d8c151832102920c947d1400f8b220d8c227868108e232d40a381450d861b0431b86590cba36b47bc84671922404416880f50732003a151c36314660a8c5184321927e3c0446b42b78a1a27da0ddc8f911e6262c47b40cf882e0ef428a405580aa033c4b941b1972e2b1c0b68b72819f033c0d886dd1e6606ec2548f33086e02cc2b0843107be028c1b98ce1009212ec7e58e2f021e0adc1ac8cc5158906ee36e80cf03623ccc27541b1819e1b740d88055086a33c450d8a17141a284c27389e9142e27640dd8a128363015419080cf00aa06c46788e1b034a2fca0d8c6dd019e01540d884be8377110434541b1897206c424d81ba83632a541ee855d0c1600cc846903704c612640d88f168377386c54a8aa105922a6c7128ec31956284a0aac155093104b61b980b31e3a06ec09681bc87f7139c3464321a006286c4f4890313ea0d8c3a242a382921d1201cc0391a11019e2c689e513c6101c840405580ce25d4067805500ce27ac36e832109b6286421783951c1e061c4fb89db08e20a8c0a483411be61c8c35a86570d4a18dc2358f290d160fec6d644db868228642c689b50a5a16bc357865f1c6227da190c3410066126c1ca8a190b1a26d44ed852d0b5e1ad432c846680cf033c36e805500ce238c19081870066126c1ca895f1a5e1ad431b86590c76258c4b2844f12e23ca42388d4d09b636b2033c055019e1b7421a80671f5213ae2f884a880cf019c47b90471395019e275849b0d3a08e41b1904700ce2732275c5a309d61a7648085f39b1623e22d1c341030e00cc1ca84eb0b46378c35a86370cb218ec48088f508e235346d68f29089e136e26d846a8b4723c4275c341063a411c29689a289cb16342d144db81ee0fea02ac05512ea25bc2a585210b761b042e685ad0643165c4b14055819e1b7402a8321150e29c45338a111e36161c35a89590c6e18ec6d68f290d1603bc18384e505e60bc45d98a80864328643c986b50c7618dc19089ea80ab136c5328a1100aa3ccc4f28d7b0682061c4ea8a09135e27c422784711e3614b46a68ce11a761ad42c384eb072a196431d846b0be63ca226dc3411b8e0d04290831d1202279c1a08f331d2e1abc0ed86b70d061ad41b98e8f18fe0f744eb8a0b136240fc7c5824106360d6478688cc880f1adc34183b98a92139c7bd84db04020e5477843979b8e27ca190c9db0d163ca46d684e1200e0c1c07780f71d3a24c2096c12d01da0ee2151c58d059a1a74318405591fe346c823805513a9019e1a084530292019c19040cf819e1b7415186e5072e286c4fa879511da2612054c39b08a61afc2038e690cca02a4116868318f60a92476c3d10aae32544c7479593ea27a44e38e671c790e5e1518795072e238e4b389651b1625c23cac8e30f2a27ac1b9834113920f4480a8665193e192435c907f143223442c684050a0216ba471c8e30f2b1e541a088ed192e26e2476c3411b16325c4e246e58dca25cc37286dd019e0a8c50d88ed13d2271c71e8c9f0d8e3efc48148ed94da24444be8fbe8dcb1b7406782a30dca23b41cbc9951322261c4ce9071072d23b64b388ed0cde2622476c8ed1b16423c4c146e58dca24244f5834108a6272480a8663193e18dc35c907f1a1a28642c6897f126223445038d951b56276a484c6e511c70a8c4fb46e586821e5464b88e3147a24242c6823906c61b92471c3411b1630cc4854795854626ec1a0863d13e5004e4ee88f713960f4422880128ebb26ec61988f289a7119c1cd896c85470a8c2698a1a8e5b0e2c1f686530e59134e15189e90546271c61586c30cb2276450b8d1508cd0dee166859f1c290a8e15189750936257c4b089630413082461542a389a60a8c4f5849b06820dcc4d2852d1396165c2d786b70cf6272c2af89b913ce155c4f18d411fc22784460853306f60aec1ab8f1e89a7126c269834113b6165c4da852d0b5e1ad431b863b0eb9154e33d8a191392283c3968dad0aa635041c080f71fc2281c4988d9511a11d7650c872d0d16363c1c084e1099e281a269c49b06821d742ab87950a5a2ff426989d68f2b0d0431e89b08ebb26841a08de30d6a18ec31b89b7138a363c35ec6bd137d18f66158c651be50a8e151863c8d7b14cc7c1468186c61a022c3c2cd1d050a8e151849b0b0e26d44ed8597154d18f6479890518561b042e68f1b11e9161e2ad834106c633a435e85870d5e16c2151c9c90682411c18e852d1d69033e06789eb019e27a406782a288c716346509080854725944f189e5068214842a884d31395033e15180cf14350e5e80a8c9f0d7237ca067c6dd054628544ba8341019e0e5c23185210eba18f453d44638a421d7453c4397872e0d0406784630f261adc32286831ff2413c6688a8509c2369c4728c87093628ba3c9c3411e364204347c58d14d1118e2908e0d0b5e1adc3418ff912b629a42278cf2872f0d040678521151616342d786b70d6a191431b863b14c611c4345872d1b5a3974270838101ee29fc4718db1190e28aa067c52114fa292c3ca8793149a1634273868f0b5e1adc35a86830c9618ec2318f7b09b615b47bb85a3059a08341cb80cf08ef11dc2eb42a392f60a8c509498b991e))) (q (ReplayFast.packedGroup 6 0xd4e2c6859912910d166bd8d8b068907961a3893080ab0d4c50d83c3002601541a981e509d628fa0f2c67f027e114c0f2867f027e134a1e1c35300aa286c1e189e8879b164c07b80388787243484789c686a7015400983c306a60f342b4867f16b20cd452083711e92237409f83d10a5e3aba2b4c67f027e2d6419a83711e92272480a8c9f0d72234461c868f1cb50f361e68012880f18c44ac895b0b1a3f9a1e1c05500260d4c1e6840713d624144e49015193e1ae446883d10a5e396c34d85850cca1afa1a9c05506a60f0a212c5130a7242621a9c055084a0d4c2a9cc97098f0d1c490435386a60152212d03b1c9635ea02ac013098e004c235801300aa3e4421289cd1856165c36085cd0aa636bc46145538bce154a2adce051185154e6c389ec8a1b14b445d405580aa11ac0094055802601547c8892318561b042e6863080ab01541ae8e55137513ae61586c11926342c52a44d3947e3f7c2a88a48879b134c27588bd13720d241e644eb87a2325c2ab8349192a2302269cf491e960d7c1b8813f09a6136e3108cb489a726e43a288f2898f3e444fa446b9f2227da220ce031be6378c46a442f9f222772212cf911375101e82c8012879b380c22987ba87330e641e1c9c9126239dc4f54399992e0d4e48e8e6313710c8619a83471caa248a02ace61137500e623882be8027004c4ba801312ca1b7402a800f002600e419080b31e6622dc4af8963089e12744b3868918da198c2108659082e0e54233897086431b7402a800f002600e42508963116e23ac117855912be14c424e8967079e31d4344412d81ee0afa01cc96512ea09e42a18039086a33f4250855d21120f0c6028ad712be0f945fc40398a8625bc4b88963195a11c436190630c6e18ec7c1896a8027003c02a86dd025a0c844f585351fea09e467e8229086a00e40098f010732276a190c12d13d604b436e8055001e004c39a8353079a128419043cd80263c041ccc931073212844da439988a60f7c7b34321942a234419089b486a704b44ed43218a4a08cc71883cf012e15a2096c6dd00aa003c009812d064210d429a8ff519fa08a413c8353073200e21a9c5351fea09e467e8229086a366c22881491a06198c64f83df0cb21b1c7df8353058202cc6848395077a31bc0e88fec86a73c0415d88e6864304b436e8055001e004c1e6832109420d4a1e6c01306420e6678089e71f762482190c0130292340c64f86c71fbe33542a58a08825b1b7402a800f025a10d429a8ff519fa08a413c80391e020aec190412d8dba0154096800e86a727944d288c10a962cc2096c01313961284096432191ea2b3448f4145864223fa096c9d50f62268a009c49d13ee127400984350a6a3fd467e8229025a09e401c412d9fea3c0415d81448027127400989f080730b0405980391981004e25081bb093a15944f989dd08e2113c4d38d3113da14ec00980b3025a12ec73c40138376127400989f313ba11c42b2909b058609e45ee80a709722b045c68ab302da3b0c5b54325867a230a009cf0100250c8e15688f6864323f44804013802612744ee42b78b9e27b2009c1bb093a27dc22789f3002627ba13ccaa11a9506ee24e89cc828b248c56688f88027248c16685931aed003e00780550dba004c4c38991131a12744ca8d0b0cc61964269899c81eb31146ef90d080271b7402a800f01ea25942508013205a258207ac49d12cd004e1e883cf12ed003e02a86dd002612740078f010942272407a89f71e8e1994331863713d6154c4da40f594b6295c46d8a271c7a0f4411985310cca3dd4531400f893a004c00789b90aae3c0425089dd11822cc44d2400f8026127400785ab01ea155c0a28f01094206ec7a386630cb209e459882d3119a119c1cd901684f326c44d684668377128478089f3134e230c1e682330a6227bc1cd8f750cb6119a0a2c5571e0212844e689a3166222fa07ac9b7138614d425085b91e020cd445e89bb138a268411981491a061cb433186370c761af2007c49d0026003c07a81bb064605120ddc54b064226e207ac54304820d4c250827903760adc07a89a513ba34944f042b78a9626ec0a48b3b147a287c2638a3a837706ec15b8a3085a313b433541bb939630ac362868313ae3fe44e94013893a06ec1cc8325002627dc7a386630cb20b444ad84670736255a168c587143106ee24e81bb05a2272c4ee8e671e8d0f7e166859f0b1506ee24e83df123e248c0a48d030376198c32c892d08ce0e6c49443df893a0b341ef80f70b3e101c22c89f2880f052472c43df936e27344bf89d68733295c5398a6f1f76252a192c94714d2296c4bf8a368647152c1918b3b13e6356c4f74323939a260471e4321967626ea168ca31127628f47dd8a38856f28743d88a3285470cf462740f58a9630ac36286c10c8a324c71e89cd134e0f3421280f50e7627b20ddcdcf136e24744dd83231371051e4db891d117a26842e789be828b27741e8854b118232b47ec86c481eb1094644400f893a003c48288f30aae06ea007c49d001e128407a40138026291207ac9db047227242ad8735136a27dc0a48eff056e0b34298901b1261004e5268fbb1279003e250849d030e003c19a8339067a311400980f5028a248478088c0828b0d8c2278cb51f461b144d3900513d9004e48e8f011179003e0a2875d0026) (q (ReplayFast.packedGroup 6 0x28644eb82c718550a164ed89b511a21b446b68c36840b127c4d14147802200e448e89c9136e1b4432681db072d02e663586ca8073051c142805500ce311436e84a1002612740088f37040a00e405480b8850b01540338c450dba1284009849d1e6e06d20a3c05500ce311436e84a10026004479b814680ab0a14490828500aa24ba1cec68b073a3ca202ac28500220154498891d18561b0c36386370ba224b42c684730c7a247c25981791bf50e7610c85d687330d043c042c78c9e1b42142c01100aa0a141ab8a89058d0e5e66a8c2b13810a16142824700223e141cb83b90732271c81d89f4873316643188d7b0d5e32644dd439793ee07941cc8a1a850b004402a8285073a27ac47b896506c60e5a1cec3c3073a18c21e1ca1b12062b344b9439d8d6a1abc31b81db0da20e744ed428580220dbc7c7813f02b60a141dcc9b913d627a42a989dc850b0a146818c9f0d721b1c31889c71856286a1cecc2b0b761564479428593ee0a144fa439793d2259438588f686a7114c16681491ca104b64f3859308f204b44e5434585ae1b0a190d09b13e10b1e256847f08f22f9a15bc6370da1004600884ad08fe0aae23c8c088553163436d42858c6216643578d7b03b6412c47c4261951224541a0892e8453010c0248d9e83cb079450d40a987a2155c01c82850a6209844e5822906e2157c05489d284c3025c29883d11a16199433186450c6e37ac365832083cf32b44d741b584c2269a05cc3e304c2051c84f828505521b5c053c45308a2272a033c0110016004c36e849d1e6e08142508067014e04fc7558e9b00720adc84f81e71cce0b1a053c00b0b6e1b74250801300420aac05340399346246c4d289a71362167c07b909f0071029e25085b7004232946208107020a01ac00e90c5017206d2010c0a5014e3be456f8021003e01bc0368581191a13ea190ca031d321cac4f042859162233446088bf050a167c01c42c7937224744e283cd136d0ade4618923139a025c84342619186248c15b89cc8453274448f826111e9019e2db84a1093a3cdc10283350552019c09f82291302079a033c2a900ce37e4155cea117a50aa649589e513e2275451083cd1421019e03380a5014e1e2477c8adf0042007c5898c8d1c0d019e03390c5051704146524285916203dc45f42299376230c49189a7139a321c04b80f70bf1019e1618067183d081649889eb094212744da89f713b60f3c2cf80f7057e11c450c4203855a23d20dac36f0369079e84f849080cf079c2ac806681bb389406e8aa1097d0046005801302ae00420c0c61702de05ec55240678302426c15680668303279410189f082af0dbc7f140118dba004c008800a81c710d429a855d1fea0b1c2bc401181c610d429a855d1fea15e413c82291bca004416040e3893a3794250836f02ae0294071828503ce0b0c0c08559040a156403382ad17bd0a1616189f11186269c84d8fb0830324c44da88d1142a0d0c0c0420593ca080e60389ae83cf241447f88f711f21ec4478406791a2230460388ba80171b7402a80130016019c1b78e751e920a1421a85370022286c48989e9119e27d44d9890308a614c41e7822f18ea3032008cd9b0021038e1238c7d0ac217ac16190c507fa080c10280e303cd0a161b78f491cea286c4f48a1313ea152c60389b31e6608de69081fd85862f7a0c0c097079e1c32033c00b0dba0154009818103fa10d46cd80110026015436e83c306de3d2473a8067120217cc47b4067850a14bc1a48559045e08dc0338e03134a194435b4237850a08bc2ac852f0692157421a82d3085e1da44f9876d0ab6269c2c68e2b0d6e1ad404b89ed0c1e18ec12f84d105560aa4270823683fb0dbc7a481fd06de3d2473a82850692380c35781db051632b447f428b8692380c35781db20950a1646688c31b1623020c0c6dd002601540058181086a366c1428011848e431405983fd040a0e34008428580260154005818106de3d2473a88d1143227dc482852f045e163472d86b70786283c4da823b8aaa194211bc58d09ca169423a847683fb091c8628c7d07fa158410182050bd613e455b81e78ea633020c0c36f1e920dbc50a88d1143214841a485b30d6e1a0c0c089050772283a0c0c3490a4216cc35b864b0c1e06047f481fd0f32281c4da81e91dad019e6c585d306922332005c0670dba0154009823b06de3e3c0a9813f1cea27a43c289f508a608dc21a855d084a33f468284e10452002c1e58519092a31cc332835d04d61a0c0f387b9141908de11b8a128477019c50d42379bb627d2033c6dd00aa0ffc009823b0516019c21a855d09d60dbc2128f8f19fa341409f822900160f4c11b406780260154145834506a6131c2d886b70d5e1a0c32581db06de27944f3852118fe278c7bd8f43050a019c47b428b8ad20dbc73a89f106420dbc73a83968477015411d855d0dba10d4009846b084a33f4682822900160f4c269400b8836002c657423b9262101c35a8637143227ac39589da846f16142cc86311af61adc357876113ce23dc4f18765134a1a0c0ed85551b9a14b43d0865108aa115c11d82370516171c26e84df0c7e13a41ce4585925a362c4904569864213ac1e18f9111f227bc4f989a70aaa4102275c3711e223d5a269ca1913d626d42c6845306de3a043d043c38aba345c3498ca70101) (ReplayFast.packedGroup 6 0x36dc09f80ef1c5e03ac64280891a9e05841b68f2d1eaa0cd422086b90bf6387c0bf4403880634042aace2f1649100e30a84031c5e03b43868abe88073214044840302c5044e80581128a9b224c5088d2d111d124e65283b105e609cc77c43ad9a0e32120b4c4ad001621e425f8169201612b40058113875a3404717811287ff126468e889682d312b40058879097e10dc21884ad001600344fb8e1b0c2a0ffc7ad838f02d203b40b0808908ef0c04375416991063214249808902d2100e0758db687ff0ffc7178db687ff04fc6428d4f1e5a0db419a865b0d6a1ae431b85fb1b6e03bc05b81830c2e3d2423b41138226329400e8e1c875b0c7c6b28c84863f035c69a420f841e16cc1d68ba6801b12fc24583ff001a0c7c42584bf108a152c24588330ba240ec2168822863f122c25f831f07ff10ec254431f801a12fc38a842d0e1620220d8c66f1035003625f8715087610b400684ad0016108434e88ad14ea293c54781430da20f442a686650c92100c1cd8a8c801b003425f8715087610b4256800b0d9a21948348866801b12fc38a83f7087612b436b800b20e2122c0b285eb0d7a15542d881b116c2329416986af06b20bb47178e950cbe30ec1268b631a022d141ff800d063e2182391c35716e11b5e00589db0dae21e238ac48b09511c360b18d9701121baa385c803193a1fd2383c81b2076209a36bc597028637c46df8c9f0d72361c3188fe7125628042f388ca8da33a346df8a348c43050c32b862120c11a7e84e8f988be71a7c4f886d10dae17cc2cb84dc8da30d044b3469f8da21a7c4b746e599aa282236bc5210a962c8c4b3448f8286123a368c14318911b3632b869f14211afe5088d8b11251af62c6859714d11a76509800b0d391a964f88521139a32b42cb8d888d3f050c65f469d90ee050c6ed89e88aa716b42a98a648cd7148429688128bf31734649866b1b4217e234dc0970ec50f861f084988d1f041408380250d1d15be67d8f2d05f615ba349c3dd1ec51a3e039838e8d1b11ac22ac45510b91a163f986819abe326c3fa45f98bf22042335c8151076311c4184667a0e61b1232ecdf31b96378c512465b9be6378c517457d8afa3b6232bc58d18221a12327c86510ee18f443a44eb89d6219a1a4c84d069221da31fc4e11a9916d648285b512e9187e1b389008c2f276c6d689ea841f22ac44884711129082e105820f175917e640c8d8b101d17ce2a58c4b1d2d17c67178427112d17ae0a187ec8bcb1fec3f985d3980e1fe22e8c83d102e301c419428d8d3e035414645c79bda214a05bce2f020e041474d806b003a386c05b88968b67221c4558895112235bc6af45a5910a21fc6d6887c8b47152c6bc85688b171394404458786b20cfc57a44e989d2229c455458587ba3e1a2b4cfe70b2e219a2adc3b115be3292191c323118115561ab84068aa73f9c29bc5970b1a20aa142c8a11635064e0c98ae5173509c67988271050913ae43a847110d113a64da88ab10ce22b46a6889489cb1f141b287e089bf0d8c3f044dd86ca258a08cc16b2099003608c81910019134e2cb877289a314a45d044c7964e1f12143c3670f89063e143818e896b018402d844c896709b472b4101802e017408040a981b602a4844449585de3e9c182446788ce0c1223bc8e5012e28ba235c1430282259a212cb79173a05b4565442388461092233cf7d05e511661f984aa88af09ac85782f285ab14d416a857e821b2bb4086419395ee064c0c68ae6885721444394181830210aa229c5331e25081e1038304831306242298715168d11560a4886a8787007408243b196560f0c1d88b1c88a706440c68b4283132e4c5a7818916dd10be1fb8442884f02f481180ba883b160420e857e82e32e140b88b40884b220444e4407880e06c21dccad507722e9a031cc4500c5101e2038fef16c1101e0b7817b15590ffe5c88b6d02da2b0a1fec2451b010f3630a8abe878731640b98b6081872cfc0bc8be88183030c0608ab4877305dc59e43b182de2c421d6c17715a50e7604b8abc872f144c67f438d8aba0e342bf4353875a0ec45fa42d581b60b521a2c0db21110b560548f3a8123032c04842c7a1a213ea134c26904ea146a15bc61f14210a4e1498a9702da2c1a149c17702d62a8a133c707162a099a142c0db05263cea133cb8f023e048c58c4205978205e455d4147844a07e2096c2450a86143c541851a81fb179407e40a981b6099c1f8406780b6430202ac14712f100e62138c250969004647d8e26801f015409682850dba0814008800f0072019c79b84a1188a26e44f580a913b90a1601c89eb002226e402a89cb08f241a460b89dd093e2692096c03913ce00e409689cb13ca248402a806713d6311416a89e0825b004401c89b9050a27741e8812d12410a1602a849f040a00e44f280111372109c2568443180908160088f91001d051e5138acd120d00e601c8147040a24c42ab8c2b0d8618dc32c863b126224b43948725123e1644724846720a6071c0e483a9073908160a3803900aa0a1415b89d712c608142c9835313990ade368864d03b630ac07b897514320b3422c420588f2276c60b8204850b00e40a38055058e11cc14282b7202a1b3464f8da913b50ade23989f7139a30ac2278344850b127c2398f37050a30ac60b86c3056e268a163c1470072))))) (q (q (q (ReplayFast.packedGroup 6 0x454433885d10c63c047b38451041104560b288630a6a06d4433885d109a052404b8b311bce151c0778f93194901562508143022a01546df866919b60614780816716ea257c6cc891a82cf050c6df866919b60f3c10e836502ce198419a84d1188a249a10ec1431b7e327c3639092830b050c08a849d02ca01546df866919b619943228535094206d433088b712be050c04b869b053206120dac3350b7106165548ec51f5e363457140558286128424e81851e0206d424883cb079e18447268054836b19a466d891f1bb2258a0c2c143030a25e44698c29067a18b464f84910a0e35120c2c143079e12443348cdb09ba258c61388be822b12844da81151e02276c22881431e8224c41ef8974822b12844da89db028612740b28f41022a0cd439a84d1188a266208ac1431e8219a466d86650c8a0f3c46880970a622ac46f383e908b6108455485b50abe0b52010c00d020a128424e811500421fec3fb87f31bca39b429a86890fb6199433d87d521921ffc07ac1691bda3f543ec40318fb61f5486487fe80430034082849d094200844d3849d10d6045424e8031093a12846f288c30686025c7368535036a05a44f7855101ea37b447c40f58a62374411786c51e9a183c4dd825f054e3fd2018ce6d12450086082800d022a0a04250849d0042218c2288de51cda123c3328663193e19ec31b861b0d8e22ec48d80f70b3e0d0c22f89b11ba223c401889ab03da0b946ea40319bca14d40b48dec8043045424e84a11bca39b42568021109a087404b834301ee14c42cf80310b9e0f3c228868918da0afc33286630cd20ecc322860f0d06186c2fe869b030a0e044378f9501ea07a437c870504b10876834894510ad00861e784511bca39b40a1848f0cca198c33486450c6e17f414580970d961a6c010892706860872010c535188a05a419a802115520a6622d8de6851711442478c9f0d8e2322140c00d0942268c006849d139a00346f28867079e39b429a81430922199464f867b0c8a183c363891f117e025c29883430d360fa41c084211ba223d46618dc10a2a0a9c27082591baa07a410bcf9513a1045624e84a1022a20220b4cb691ca6323208acde51cda21e44ed89f7136a24c4468814312650416006810502d20454272800d0942127440187fb0fe61fdc107c54b1a7904560b484a1093a045442e886b10e6219c43182a31ece11444268f0104130f7c42a4115893a04544b389f106ca31fc36086271852366480c4115893a11ac2508209134604544af4209893a11ac1e78491193e1b1c6568dd312dd05a6404849d094226d44ed8a1513ee28644ba82a311a23c047dd8930820b041400684a102d21fcc24e88030ff61fdc4c0868882d32024082c00d020a127425089b5134e12840b441e7869e073c10b416990c6268c0a18dbf193e1b1c0f34105801a082424e84a1041e0d441a785b71186273449181b5012e03dc25f84a102d20a04011810515390a06789868f1539083e0e78c451bca085c0da4209841e0034250849d041216dc1a78351050221cc3d8886885030cd41e78143092219943318669193e191431b85fd0d8e0a04228829907020874789801f0046394c052828a843b08746ee8e988533114434d8c6711610826250849d039e379410b84bf027a3a6c1044281995a275210bcc45042d08764588de918cd083e006849d13ee128424e84bf084205a44ed820f115622a410e8335069e0d4442d884f01ee025c34b8c791d36171a10ecc450412409c451420f88420f3c0a18f410cca191410783510501083e0a18f410cc618dc33283cf039e3114107821d02863d043318637188a083c3328645079e101c70b88d10d962552140cffb11a108762a182451e023cfc4aa42179c2e37d2107c0f70e4e281a104c40707623be41408f01078505a66f28ef8827b0f341d841159ba636fa006c00d142e30244f4847113b1044e6a78c84806f3d6c1f0400d897e00dc21d8435095a00340058113022a1fdc60484710ff1045640a882b04122082089c835105a212440c8d8f1abe210435a85330c6e18ec7c1400d897e00dc21d8435001a044c34287f6822720d44168d2d1091003600684bf006e10ec08a8113027a3b142aa8896827b329471783fe822b12fc01b843b086a185409e820f022a0cd4327413d806e12fc21a831f08ee321208ac4eb1dc5044e2758c08801b12fc01b843b086a0034256811300160452089c43b086a044c08ac83f103a17e43608c2a8227100c43540b799ea0a6414b4037801a00dc24d86a513ed00de01b866b1012200c2d085528123076c6564037801a12fc256800b02d200dc43580910a9a402c05b835f022a044c7394115964e193a089c6151c522a7c3274091801a12b4005803710d6024470d40b78c8615a2048c4bf001a12b40058169006e21ac30a80911d3636da048c431095a002c2108091157e2a7c4398b390d5e076c35b864b084214842a58afb0ada31fc15384e1113e0d7c6d3842b06b215840ae8247053a0c0c17d821d027a2ada048c00b1c5201c427e88731c52045400585210a9615a435b86b50d72192c31b85fb0ada15c410b889f1b4e10ac1a48283027e03bc0bf81830b4a025c0484037895a002c25f8113095a002c25f8403006e02dc59280b70c2a36da01bc4bf086e10c42208d011c5e00dc24944418c2a) (ReplayFast.packedGroup 6 0x8ea152c0470086157c1524111822232b219dc04900ba0184244804315fa0cec3cf84730f2d0cee833846f0f550cde3af846f0ecd0c1e6da8d0085cb0b0c8538bde85af201450b834112e10b56228837a856f0adc0fe425f84c2201c130825f04c21f6a164c3dd0c1615747758d04857f2dd44da42bd92d2328c19c887110f21dac43542a39f3e308201bc8971c5e00da14ccb5f16e205e40bd8b0f155638bc72288968517390c16442118422184a140c1a12155097e19d87e0819f10cc067425988fe0e22116c00f0fb5087629a8cc28413157c21f82bd0afd07ee6528d97157d036e06d84b283770d8c40441b5913626520d8c00f095a004c6fa800a831715841d041898a9237fa062c0c51cfa08846c241858b1a3e920c0c1a51e95055e11982cd066e30c2088ce0b0d550376117823306d100de58d8adb03162c3a00fc01f001a2a8401b811101ba21e2088cba902263af471f8b830222062c57f403782ae126c00f85ab006e097c06ec5a310e500de00f800d175212dc60281570936062401b818107de2fe40c28ec31d7a03745ab8ad71b6e06441f2866b1b6620520c2cba915422e0c680818b1d0e38fc57f86931899060654a846d0b5641c401b8be90cba0d641ab86b51eb218dc6eb818502cf21ec6054157803e003425b8aa102ae059c089818110f1059e5508e8701d23af471f8281164a04440d841579752055c0c08167031337b41b68ebd1c3d059e0c08ba902ca059c5c141818b4606ea0b3c5f3031a0604819880482af0a0c09d83171bda0db47618ebd17e62cfc5ab8e1f06d6177c2ed413b82ca2e0c09ac89b0fe217ac4ca401f803e0032054c52f0a19007e25b85ab154204ec054849b043a04d40ab801f1ce203746a78abf162e1f1c3e486810fa5007e10e8aa10b56007c05d88650776425200fca951542157430580330ce202d40468e8506ba007c299831303f5055e2d584b7027602a409a82091542044a09ac21d152a2a842af8c2d039a0db47968ded048e3e7c0af8533160604d469a8cd318ae15ba09ac55f0c1642341478f16815304ec54a8aa10b5612a46878135045a2ea4054816702ae2fa4122817906623b0c59f4167866a193c43c40a98abe37b47e080a9173104d609d85ab0952343c54a8aa102ce04d40ab824504b20cc20abc4b708da0b042c0839709c20cc40ab8ec31dba2afa09ac4a91a1e2a8405d8a95096e04d41a68c69031204bc44b8e53064e081a0c4c485036a09bc1e24135952a2a84160835d0b020f147678485026a04bc2338d97112d059e2d584a9154212dc1b68ded07aa059c375413b896e16ac0c4849b041200dc09d828b098e2fa2145c4b7031208245508113096e06241048037154216ac61685871a02125c69a90370c4504ee10e8a95154216ac1ac83570a7230b47ac83751606119c2ec813b162e3a140898cec83132a5455084b70b5612a40b282990516157c6168fc11cca0d6419f83c9090a04bc2c38e0903110a660b285ab095208b42638b25026a12140da83c519ca2fa2145c3751696064c0888e3e85032a847438e3f0222105a12fc4e9115109765808b8284b33af4089422d8f9a1f4c3e88d8b0f95059e6a481671a6906c684a882503622072104c12f1aca082210ec1351c5208267668515093106ee35f8898836b12dc75d848508fa0f247324113822634020c2ca6714e228b480f8a80830702cc1ed4181908e20a4337883882cf40dc093415789361fec3fb87f9100220243fa84510eed04565f88beb08b62cb2082cc2d1c9a347467140558296165c166833b0b5e00d4357850b1e31008616b86b4801b0154006849d0ff600840068105095a003c7368012820b0154006849d0ff60154010800d09421274049800f06de0d3c7cb8f5d1836273416189a713e6230c19089dd08e20e7202ac055004200342508105022a055c0b389450302060c834880a830725141e786890cca327c32486c71f7e1f641b987f50aae10147f087d483031fa481d87e482cf25143834157928a20b44248825106a11c4645839b1085045602a81151006003425080550fe6152c02a85d2822b0154404410580aa008400684a1020a0dbc7cb87f306de39b43fb87db100a1fe4344859f08e235a433186b30ffe196431d838119223e546a981091cfa13842d48304820b0154010800d09421274082880d102a34b4407410582ae20240828a1110521f74529882f0d1211c416b8662820b152c2f240558042003c0068f0100420154049c4ad0025015602a8021001e00342508e6d069e26d45ac82c3204a26bc45d86bb030204fc6ed89a480ab00842568013001a008402a800f069e39b4049848281df31fc6e688fe8127003c1a7813f1c9e3d040f48c9f0e321b1c04981f71e9228045e38a068127003c1a78b59027e3d0433186370c76024c332860f1c9e07a463988c113ca08b4298809706460972049c0931e5236b418380ef05e1024e5088ddb14310156010800d001e0d3c5ac8e6d079e276c4878c9513950086006849d020a008402a87fb001a041401080550a6a06d43e287e102962024330862d17021fda02ac05501261274435409380aa12740b289f7022a259c0dd836502823c0449180f706720b346cc862d0bf6060c04984251e120dd47fb89ba822b127402a89f712ce0d944618fff18510156250849d00aa)) (q (ReplayFast.packedGroup 6 0x7744eb88bf10ce23d44e9852506ce0fea0fecded06da394c78a8071043e2a4c6b2830480cf019c4e880918122276a0eec203117d074600787f68123147c4eb858f09da024436c86910c6a13240e8891f03da22fa0e8c34f11dd02464eb851f117e0ab43238091123e0d3c60d8d55178d02462768dd5012219d205cc00f03a235d44a68935116621644a88451079e050c05c8f3c83a323644a18a5f06862ed20e7cbe9167e05f456b41b58b22164c2c7894083633804750800c82ab050c841409f8b1a11cc258409d8286340a01cc4a107c6027c0aa81cf013a07043fe80390fe902760e783e3013e05540da8f970ffa159424f81b1030e093404e8c3f21462d6c602409d97520f8c5948c09085e049404e8ad6836313940d841cf9e02003c0da8f97039e127c0b241cf9e02003c0ec8b251e02003c24f81d9036a3e5c6208b4b08aa2e0a0dac56507c605546f281b5093e3c0400781d9001e05940e78b8317522c943e78e011651073e007842f0852041c0fd41b5893e0f8c0aa81b5013d06fe05587f4836b0d7c63f86c119261fec3fb8d0b0fe906c60b28aeb16ed063e3f587e51a161f9a09dc0f71621027e0aa880902763c04007849f094207640c78351048a3e5c1988f2d011621e474d81fb013e058c0768c84831f07644b48165031e2d7a09dc13b1e0224c209dc80905a604ea0acc37502062dda09dc00f062e127c09d415582b2055440481b11e02003a0d8c4a113fa202443c84a1038a076472185651e0206c41a88245188a36ec27b8abf027a2aec1c48da318ed06c61ba8731173905560ac84a103620d441228f9718e60cc41af81d9027e3c0424f8c45039e386404f8e4502c603b46428154836305642508f010362003c24f88050fc21f6c3fd87f70b221eba0d8cf011c860dd408186dd093e07645ce816516f206c40e28aea83630af43e2418f8bd606d20acc1591e021fcc256800f03b23574431415993520564780891a82b326d42a5815906a2091424e8c7313461fcc4d38f0510c505660ac87f30672257a0acc9b505a6152c3f9895f001e0b3434c886282ab21ac3d4886682071cc467c88788203086c2ca40ad98aa1e7413f405f872e017c2bd40a1864207f2043c5170a26035c04640779d7a386a033c34f1889005600a820880c300543e0401f802a007a006c0150019017e00a853c80bb00540aa405b802a0742024c0150871011e00a80ac808b005475c4043802a19da014c0150051006e00a80768033340c24883cf1349005e7488e3709f9005602480150086105c080401580321bbc00a801b0daa017402d80a1001e12b47f18012802b011400a801b09763c7200ac019002a017402d805f00c2112c00b80470f7e1d343de86fb0206021c03341038032005437d86d50092338411d871e808f016c023801b00ba02860ee8f1c80cf006c0df404780b6018400b801b0842006436a805d008e010c02f86fd0dfe1ba4290854b06820c7457d8d910dc5005e02d80150036011c021805f002e3d24165829b0141005e00a805b00c2112c00b86d500ce12d400c800f06ba390c653828b031e1b8a00bc01500361b5402e805b008e005c021805f00ce04f40818f4918360b14050cbdf15e2187438f401b8842005402d80610036028422584b503620564252805b00be005405084b500c2112c00d81b100ba1b542108159010e095c735800e82b30f4c0248159027e0d7c0ad849f002a1b5411487bf0e9a1c7c3de823ba08e1e6a114c6d50dba08a43e187510e421e9c29085971a5108a636a82290f460e643a342298daa217c3a4871b208e1eb20d8c0150142016c03084210032017402f86fb10da1bfc379885f0de9028602284ad0036005436a805d00b6017c03080a1010e0c9c0d884470942002a0d8c6d5095a095c2dc800a814312b436a815b0025006e00d84bb00ce006a022c6ef0033011402e805b19cd005600a805d00b6339c05084ad002a00642d586d5036212f400582bb0de906c6050804900863424080d0950eb5028603380158032005c00a801b0f1a02840b18101199a3c741af876f0b7e1d52080c01b0142005400b81631e3a006c050835f0f1a04fc00c876f09b61d6a050c0a10092010c2ae83dd083d028605084ad008a00642d586d500161bba050c0a10daa040436e9091066e0ee2050c0a109363a9a050c05b00c2017402f90ad053e01143c6801b0032028436a81010f1a006c00c8049008618542008b3702f218f419d89f881431b5437887910e2e056c8238742808b010c0228c848037010c02281b7014100663c280170032005400d816100b601740ea80a18086011444b86ee8037006c24e8067093a424436e8061093e016c0218045036e125c11484450711006e02d805d00be006403080870036011402181b680371b5402e805b0362077200cc6d5003239b400740199cda0284689834900b6006400d805f00c23e5c0fc823b092e127424f8229071e11147ca905681430d2402e80170daa040c02d81d5002a2ef40508ca48693017400b81030a6a0d2419385b88693016c36a805d03aa329402e805b00be018485683fd06a20cc219eccad0dc90aee0248045054b30242328c008517016c02f80610aea1134145844a853f090415d855f053d063e0238043008a2bfc5ef818f0ddd08ee02d805f18e20a94160422f845e) (q (ReplayFast.packedGroup 6 0x12742508ff5047e272447989b713423f544dd423f95fe02ac48288f511e23eb447c40bf820e003c0ea8f2b02ae01140868f23017d08f630f8a18817f2f845e98bdf01a600ec07080bf001e085456b802b15fe4294604823f180a2ccc1d9835d0e82093411e8bf2847f08945f4423d8512177211dc00f2149089621e800904c104b60ab804517a504360078157062903665e08bd702fa2fa2041c245066209140048fd71b0606940ec80d903aa04e41f883b71e5606a476980831e5a04b401283a3212e158c21d8993212a0432096c16309360762091c6951a72284208fcec3157d04366b182a51461032e1b787c4801308ec122833100120434178827d0a3a09dc0f48fc316aa04b472f8bdf01960edc5d440cb842a09340658123023e1dd44d78a010ef20ad41c387b2823f048c169824506560d7c08f8c7f14321e1c3c58a0705a2175c23a89ea823f1b042e6811f140a26ac6d08a02823f1b1433d82d31aaa1dfc50b877b061e13bc65d410d847609147e18e5f09ee2ba45f1400984ee397c122833106563f0c5aa812d0012089427f8dd7047a06947954009849a397c1228fc3047609dc630810d001209147e1812d17d20cc45aa902b17b203fc006807300d611341c48dc480132ba45ef8be917c62b645a0823f018e05f408f8009061908fe5f482db168108f600684aa8477091417c832a84530e243fe421981ca086210fce1b1b85086e0478a61054508662f4834a842f205c02c8844842701bc03680e101be415a104c95f134e351443140f1858603c45ef41a383460762101c2f905e107f61a98bf707522ffa0f7c32313c9018e780806283d71a3457541e1835a34ca0dac1b50f6900d625b8034826704cc27841dd812e135a0ebce7b1e5a081a0b9cb7902e62cba0e8c40f052e021c204417f81a6069c855415780da42ca0a7c54109490516765841680d3036403481d6804f08942668026826b0a3c7794121924a27ea079caff066a022a078c88910050326007891f210a219a04cd00b2185016666383e30aca0164602409591122f7a02cc443199e00d202ac7f50736200201ac4bb001900be24580551012003c0b285eb006a00bc02c907106ae129421d80391a1e02645844059805e128404a880880ab2024017809509421304017803500b20e4402a409993b603dc535888b1279025600789db10f2050c00781d914ba07145af8e9b21422c6a02ac05513b5016601a802f048a3bbc4ed8de500ab079450d888b139100e67008ea1097d00d650a802f07c6276c49880350072147c228890514361e2c4048a190f0e07942a780f709da2d3404a814f114a34ec15882af095a1c3c02c4039901200d4498802f0982051450a8a19007213b430688d0806b00d402a893113b600bc2508f2d066a025640489fd001e03dc611887880ab01544ba4035926201544ed8451005e02544cd899f0a3e026406485450fe242c400780f71ac235c401a886118461ae41c083d1132e17ec4c3842d0d3d03264cf88b92002138c4b6409989161fc40078134812b24c44ed84c104a6025450d85271efe114404c8825001e03dc6b08347111a308c35a86b9148e18dc2fd845f02fe11b40e0800c81330f446f68f2d027e0cd401a40959f8a00ba02ac9db005e0154404800f0292216c45482cd06721cfc04a884f0d5e343401c88ac80ab276c02a80990fbe055c3eb409980aa276c01788b5013224c407b873f18461284470409980aa22d418b848b030e05940a5835b16e5015618b848b030e05940a5802f00aa026448c8722813300e450a405593b600bc3ef88470a3e00e402a884a812b197c61d8f6d01e500be4ed89b50716114401781d1091602543f8800f18ce04d47b9864c812b26d41c583cf08a207840e8859d048a02643328663193e19ec31b86b91b7a01f423082df2086025442540998d1226d204ac3510a863cfa017c1dd03a2025426280f10c9a00bc513881900fb1144633402f81e2193432081dd012a13140e881eb098600bc16681e1049a16741e789db08a237ac6338727024211741f380c905be0ed436f85d519de3ab404c807d1dfd03c64ed81d101e2197c34440f19876197c51388190b7a142c079409583de142c04a865f01e2289c40c80f388a23e32078d03913b502560f7823d047e14140e882cd03ba167433a85f70c3207f426587711b7a0e1c1c2882d0f4a003c0a4833911220b8c17080f301e208642e280950b9507be0e881ef08a2268c41681490b7a18b464f908283df07bc0e8867503fa36f44168ff30c5e16f20fec619059a289c40c833920f907be0e88c3b0b7a20640e88c3b0b7a40e441641e1901207444da89db0b9e23420eec9db136a0744354867d0caa0e2c2288c67101107460e88936824311441c58727024211720e8c529128e0e2c1e787370e721a243518d51207219943318c9f09c2084c1da86450c6e1ae41f38deb0e4e108406481210baa18240e886510ace151c4ac81dd1b0e25720eec5350af107460f0824f03dd051e0538e6d00ce2752053c06713aa074405389cf03b211fc3fb8e9308f22e92053c9db0a6a27346f284a11346247c4eb87f710ce029c45f815518da199464f84210cf61914363869b1ba20e0447a855f1bda15e472989d3028e14ac10b40919e9e3c8a033cde513b6019c04889d10aca1fdc007853b03fa) (ReplayFast.packedGroup 6 0x3acc54c4037895a127400987fa802b005401b853b1cd6127402381650d1a2e0a023c53b1cd6024a00ac7f7006e3c0402a87c5002a03c402388090a7639ac3ec84df0ab2127425085c30d8a1b04649818f0faa1fcc7f087f4808f09e40714015806e01543e280610a763c0401a8373002a02cc6608183054201bc03a80cf059500561b988030abe15e427a857f09e6016c00a80470626043c5574061806e3c0401a84a1012a1fcc02c80b3082e3b2c0628d5280ab2024250849d188a0cd401b853b1cd601543f18fb9102101560c384e5188a0cd424e87fb0d1219a464f8cdb0d8e1984654896c806f12742508c450a760154038818701ea0d540b480371bda025201bc0f5094214ec81480a5093a0154622835500ce01c40c38169036200dc030809701ba246a030c8c300c222c201bc13b124603dc01b413b82862aaa07ac071030e01540d8849d094231141a8816501ea05140c3868d12c604ec48a4145830e1f9c3f887eb0fc6139410740f5988a01c419a849d01ea1f6c166880906ca1fec66f87f681eb31141a8807100aa0cd424e84a101ea26d40c3854b041103d6038849d030e31141a8816503620cd407a8365028a273441b891e828b051410e8922828b050409d40f580e2050424e8187188a0d440b281b1066a00d44ed89f7126211447b380f70cc62c346f3863707ca319a038c25700e212843e287f300aa3114250803500b203d43ec854f0a460d4424e88090fc21fec26f8239079e388207ac0b3082e3b2c74480c5877a060a038c055006a1284622835500e21f1404a83710fe6016406280b3028a3e5204ac56505860252038c4a10a7631141aa8055093a003c127807117be37b442840558516015407a8c45066a1274250880304ae056449a8917129a250c10ecd671ecd056612b8de112de26bc41b89f081eb01541458c45066a127407a87db04ee1f6426f87fb02b2164c3f087f7059a18a460e41598fde0b5441540f5893a14ec2508c45049e003c02a827703d6056202ac28b051e015407a849d0a761284622824f001e0d440a381b1021a087449188c301ee025c01bca9d04c2020401b421d801e04342288143091e2c3c3328c9f01ee191436388b112521a6c654838106be092422940f5893a14ec2508c45049e003c0a381b11236043406ec9a700c303dc0a18b0e80ab12843f9849d188a0d440a384a10a761f543fd80f5093a1fec1e784511002154429886cf0da61f6c0c3848d1a7a19943318651045e32e411a823101ba1f641678633043a43142e480610ff20e0c02a8376851f31141a8849d028e1284401892b13e226bc19a810711950a2e50c8c45066a127425089db136a20244fb8931020e23446f28fbb12e905562248154843f016440a4107801e025c07b8b1f021900be0178a06817f0434228848f193e1b1c19e4071869e003c1a881071e4a024429a821d1bda003c0ec8f2b0c0e3c94048855f097615e403180bf00e1041e147849d051614d414783511e620d3c007829710da041c24b832919863e7c2bb8f4f0c7212041c441078ab63804083821f07110a5e1838497064e0ca428d86eb0aba0a52147c4a3069e06c41a88f311b6d0a2e1a88f31069e0a2c0d88db68517128c1a783511e6213e42db82c3048e003c24e8f6b19ae041c1468ad1194a2e24211408d8662144c28b8519011a106a114cf2b02ae13f2113cde503cd088670f8ba883df07bc5ef408f811e298428d41179bea06947f140db9f9a0bca065c14f0196036a016c1170059032e065814f072e0cc42c08ec31d9e0bc2065c0cb044e08847618331154231c2110c14f01b700341c486dc81970bd41788229065a3d2c1988221048e036c33c82f7112e032a114c2f5044e053c1458f4918360b0406d806f0f3a3c5c0068abf04510a2e17882b305ee0bd41698f2d01b62afc5ab8b3f190a17ba0a7c28b0906056c0a741a1834212520a7c035029d0a2e086828b1e5a0a3c37580e9990a0bdc07482f0851f035c6a7808706610a2e0708c5104b60bc2113c2270b1108861108e0885130cfc5f4427d867e09f213fc8050ff6362c3fc427d86b22fa213bc535006a16e46168354805b00f40168d2280d303b40d0812b00d109866fc8ad684af003c086425382860a62086c867043621dc2cb810c8437094c436849d10ce21d427588690436218c43586891aa2198c43786370c76403a129c869095a21d423f8c6282f3165c6be8c2b03b61b046fd85cd02f2372a11fc32717d1086e433821b10da21a4237906a843721e443384a110ee165c24d886b1af621a2086c10d10d107fe35a86c3181d043643a810d08fe318c436410d90ea21e443b8d8b10d6043443a886f1b1e41d2086c10d10f221dc43a8d8b10d6076c433849b10c613ac31f844f08ba0e0426741db8c9a18dc0ed86b5181d043643c88770db621ca038c07100e60b1c35040bf80d601c413582c105963bec1ae855f0a6a008c10d40b99c123aa414885390bb1018e0078f231e5607640ab81d5008a038408380bf047e128424e810d00c631140ff8e0701b202e2086c23f017e041c00781d501c23cac0ab804503b2043479190a5094212742db81231c0e2f4c127c00f1b2e05947cb8168847f02fc00781d501c2034c795815703b23c8c29a841d002a151c24e8ff5001e08fc433887910ca003c834886a847f)))) (q (q (ReplayFast.packedGroup 6 0x1bb412986d2811b083c38980d3034e37b4046420f810a1c4c0d6820e82ef06b46b2806b1e5a3a7a057c1e10e2502163898303045e0f74389803f00822f2c2068bcd010a2f0c0bb81ad034e39d45b28b8702de00da042c03f00822f2c2068bcd045e104c1ee87131c5e05dc0d681a7015e39d45c38037010a0a4a0bbc03f0e2638bc5908e4509322ae47638703170e00345e784af02ee1ff2117c3010e25089e1f2878e844b16642c140279ac6009c16e419b97e62bfc0cd8b56843b12e468c421b81c2086a000c0c704aa00ac000421b81be034c1c642178112058c0768220841f022465941db895a002a000c5d5019218240004037806e1fe20ddc59703b6117a01bc7e1021e202401b87d903762d243ea41bb806e1f643f0810f10123efc36086270e121f6c2e686c30c76361c3ff8da709c206ec3fe820f0d4e2012107c537021d06ee0878537021e202401b87d90fc23efc36085cd03761fec697849b0fe506ee01b87d90fc2043c4048559037602a62e087f6806f043c404803704fd027e33787f6806f00dc3fe80a900e2027c40240a99012043c40180a900e232b42b083dd1c6a14fc36087f30ffe173416c4037821e00dc40180a90ac20f743fb80711c6a14fc3f987ff10f641b2054c8031012043c3f087f518561b042e68c030fb602a43ea8fb70fed02a661586c50d0620043be904f041d00de404810f100a00dc30583dd093602cc72684e5015236ca01bc80510121fd461586c30cb21fdc2388036813f043c62982410fe61ac404f87f4841f3d843ff42099cea041a0f4c80501df24041048207021a025c290820f143208f40778335069a24b42cc8fa481df159450c809717d2360c1a3892d0bce0be41778a0301de21ec0f48666841f025c4b8873313ad0826480800f040e41644b881d11432355c04b42078aca0ada0eec3ad1a01063e049818f17d103160ee80c517d106060c08f48832b2e0c5ab819515fd07be761815283db40dc20b401380260a220f5c0130449079e00982168243004c09041e5802615f20eec01304bd074600982d68383004c0f241b5802611620d8c013217d002e009800a8327004c462418f802610f20c1c01319d505ce00989fe82d3004c582415980261d020a9c0130bc505260099070828f004c6884145802628120a1c01306b104ee00989b2823f004c3c141178026240a087c013100d041e00984a48207004c50640f78026271a07ac01313d103c60098a1a81c7004c50940dd80262762067c013094d03260638cf6818b004c1ab40bf802612aa05bcb4b030e38bc0c98e450cf20cb45f981870b15029e00984a8814b004c19f40978026285a04ac2cd1ab1024e009835c8123004c4fa407d9016016440f4071802609f2033c01312ca0d044f44061802608da017c02f116d016e16181ee80ab074405b4037a19e2002018c2871011004e009847f05561b72017c2ad11d5006666a8800802b2f8417b8d008027128402d802f002600dc2458015014e03244b14015806e00bc009805b001e086c00c8031006a005478280bf0a8e14d41df857f068a358c25c8abe8063004c0d84019866a004c01b848b002a00641a8814700aa1a24332867b006201844638107124d018633186370cca19141e7838b0d9601f4458405588a206d43f989b1123622ec4d5800f01ee07b410d848f0cca198c33d86370c363f746ea4019866a00bc009803700aa1fcc4af800f0031015601b8013005e0184228848b002a015448a896b0fc20e2c007868d1e7a1ab403e4055806e004c0178061002a006400780550ffd006624581eb003101864b187f70292003c00cc019043500be0098037002a00ba009c4ad00c2019c0068071022e004a038cf010942019c0068061006a00dc2458015044e3cac0ab868d02ca01c429a80930122157c27d85788127005478084a1006a0184033800d006e122c113868d02ca01c40ab8f2b20ad01c608681571e560704792807109fe2df2038ca151bc2232c4d78d7f12dd019e03084a1006e122c00a846d0972019c038822709160594086868d05320cd400c83ea80cf01842508f01006e00544da8a0713b60e2c033407180c23c042568013097212841a78df5204a047a033c4510b36306422e813f0292194c6fa88b70c8a1a6a030c4a100b71fdc00a87ff0fe600dc02ac8051ad21fe200cc6610c5e006201bc05b00aa127401b8015001a12844e689ed134e0f04030838b02ca07ac5bd405b8972127401b89f7021a015424e8037002a016c4f6896700c212844d3406191861fec4e681e70b9e248a02dc49d0ff6016c1af8055002a27b44618325046630a43158cdb0d9231fc39789f113760e444e683ed134d016e0e08055093a00dc00a805b00aa127401b89f7021a230c4b3836509421fec0f58d7f134d016e7f188c313e63cac0ab87fb04923d4c031806b0256081c25084fb1bda38940ee89a680ab128424e80371bca05947808035002a06c402d87fb13e201545e98d1f00c2019c27b8b1280cf00dc780849d0362273400a84b91e560e4c6b1406184de0ae4138855b17d20754086817302562b8202dc035185a015678081b1093a273401b8de502ca1fec1ba89230d1a040c07b8b0a808f01643f94037806e1274023800f0ff5011e24e8f0109423f8c1a78df5204a39b41b88153034a003407882c30642) (q (ReplayFast.packedGroup 6 0x39040bf83a302720a943fc403f81d203ac0048f53048a0ccc12680f9007e01a4076816300f22f7c5f08bf315fe2b5c10a85ec81f3066c08640eb81d2043437580e9048a0ccc10b810c81d30914658813f18e60cd4004800f1cc203a43ec8809021e2014400837d0ff239843fd810f048a31cc19a836f1a56118c3f980eb01f103a6004800f0ff220242ac80e90a06043c1be858281d315642dd86c1192639bc3fd40dd810a302a004c34d0012060406e90b51e4604c417840dd869a020c004c009069a09147a5832b056631cc06e4009848a0d3419580091e5a31cc75880dd81d20432020caa1008103366ce819d1b7203341d58c5a8147003c03880f501e2025c2399063028a369c270811101b9026605b814e812b2fcc0cc8afe803b38fc00e8aa1014500be0868099035a0dbc04a802f17bd06b61b9810c81330c5c038400b8aca0262003c007001506a610d800a80b7159402d40618aca018203ec56500f9069e2b28dee8143159405041918aca08a20c6d0570015017e02f800a8197032c005418b8426002a0bdc56503cd05e62b28f2482ef0794005416f8aca0b920b6c2c90015005e2b28016820b0414005416b985a002a0b0c41d0015053e1c6800a829b0e5c00540118aca00420a5c565177105065ae800a82531594703411f8d62002a024c04900150476581800a8233159481a40338066002a089c5651825042e2b2847a820315ec00540ff878e002a07ccffd001503ae1ec800a81cb3e6c00540e38aca08aa06fc60b0015035e777800a81ab15dc00540bb8aca38b205bc56509f902d62b9800a816714e400540af8a66002a04dc5650ac502562b282c2810f159427f40858aca13da036c435001501ae2bf800a80ab08b46514051806a06d2027c035036101060c3811280172754027804113ca2854005846f089e015402880e30b2e35f40dd866d03fe30bc32c80cd187a11a41ca806b1386338447f9047042101ae237844f0376165c0ff865908d203946be866d185e03346158179012a03e202ac04112de01447c8810c80a3061c027c00b095a07646b54041942a038c33789f08017002c50a80e30b2e200c02780411411013e50a80e30a0214bc29385bb1196280436085e70b9a18c4495400b92de285400580e30b2e0d9401b83410282305436085c30a121404312905c809b061c00a8d4312a63212005c80300160432025c0bb112d01060718ca10b5900fe06f82808053119c08082f2800f017c7e1400587ea0152000ce45066a00047c4840680030cd4722808901d605840008d07048e0cac159814f03d5000604480eb02c23e2419a800518360002002cf891c8a0acc19a808901d605840048ec3001a0e240c9400385660022000ceb1000e3694036806b01ae035408680b71a8600040bb81d6800302dc04480091cf60c5c001803f05a60cac28b851902ee1054002800105d62afc14280291bfa2022014cac917362f6c5a9811d04aa0862000c00505a602dc17a825101d622bc468802906ce098c1bc88c115922e6c5ed8bef16a62edc5f5810b02f6082c1d78000807f02dc0048e7b03f2094445788d1116203fc1b3817717620a12003c007016e0432003ceb1190203ac55f8036800b2d445f281911729000e3898303010a1c4c0028003034e37da001c03f170e000c3898085000a19ca001c03f010a00147528ab90e26012c0268187035a2d940b681cb0c0633bc01f8085000a3a9455c80411796000c1d08bc901362f3457c8128800b00fc0428713010e06cc0d38b87035a02bc007803f00822f2c1d08bc9178a2d940c3804b009a0144027867f023e1d643b2873d0e52072c18d83190b32180430285f5000a35cc2698006815f00fc38980870366069c5c381ad16ca021433f82d3007e01045e583a117922f140c387130096046439e8b2106322f0c17e82ed077638e45df8baf09aa2f3c3db8bd0810f021c05a803f170e02cc5e280851c462ae40578b6502da351a05ac03f170e02cc5e280851c462ae40208bcb0e260c5c12380b5053a062c5e4814b16ca03b418f8e3f179a11f40068bcf095e089a0a5c16d029902d618b803f01662f14042828d1a6e0a542888b65065e05ac0a640b386da00fc04380851c462ae438980b303c22d92059c03f016a2e1a043c17f0e25021601f81a902960214043820f16ca02cc0c6414b807e06a41078b65010e0214389822f178a05bc5c381a7046208cc1b0814b0e3905be01f81a902de2f0c0208bcb0822104c1078b65010e05ac01b42338dc20d8c380416b82da05ac55c416f807e06a41178bc5041e2d940438713063208c45c3816f029908c647581a70dce0d9c3a7422f807e06a438981b3041e2d940438085031906a61818712831b1cf43b6814b0219048e2c08122810f083c6f68713010e0bfc0c680d303510636389808703663ac4107803f170e2ae401f8b65016b05b43694087841e1c4c043808d81a6069c12580b4810f083c04680870e261b4c20884131b6a05ae1348080810f083c18b871300822dfc5f68087031a2e7c0a6816b045e2cd47a48c40831b034c0d3841906650536025804d031a0532043c041041e2dfc18b8713009601341998245010e061c0d38b9f045e05360a68ccb039508be0b68081159d0236107808d081a0cb4020803f17960bfc389408d841e02143b6808d0906) (ReplayFast.packedGroup 6 0xd401384b91d8e31440ab8305016e04d40914027801a1c0c110401d804200ac013800d03520754010802b003a063c010802b003a009c00683b7026e00b4763816d015e0bc419380da805b03140a182f0804f0084013802b83b6056c01b402781be00845508d4f00da00cc0b680af152a047414884b9021a3a1c1104021800a007e0ed8f91006d0076059816c801300240624005800a007c0958e2f1e56055c0228bd3004e1fec00e8809021e00841af8ded0fb21564054402782a600741af849b021e20243f9852d1b662012010c037000a007c7178f2b025604b200ec01f1c5e00740108e4517a500865c1809502190076002801f1706043401b801d0129007e00f810d17062d5c0cb8bf2803f007c0ca810c803f00147228f8917a600140ab80b9170600147228ad700f6007c85b8f8902361c4c2368153006a2f7c0918b3f16ae039c5f08215018e00ac2368c05167e0ecc07d80c9005a0934013401f9812001409c81d501a62e0c08680950602065200ecded01190026001818e800b0434680810d06020972001c00901d20434010836d0006001400e81d91752051c00f80390fb21fec40480ab01e6325a01cc04b084e00ea00fc7f5038a26f200ec03d001203a4010836d0006001400e832719b20d7c09f801f007204340238cc9022e0d1c31088e8808f00f400480e900420db40018005003a0d7c09f8047003d012e086803b18823212023ce9b014e2cfc01d817d1ea608ec56b8be107f20b6c6b18938807b008411f801c807307045f4401f821a1f6440487db100a3744361863b0d8a1924256801f0fea374436385ff0156067c01e819d024a37443608c930d8a19243fd86cf021e0f4433780cd1cde014a00fc5930b4e1fd43fd86cf0da60c2c18480cc803b007c404801f000a007200fc00300420db4074810d0012007c01c80630256065201cc00901d200841b68003003e043444b8c411649007e72281ab084e329200ec7fb013e043a002c02106da00143ec800301d204340df8245003a0cc400280090fb6000c010836d01d2043418b80390be2007c75182f70095007e122833109160db40868317003e19cc680401f803e2b9a01cc7db09163d4c0d581d915ce007c12d8038803f093473f8add15de039c139826b152201fc5ef90b90bc2054200ec02106da00143ec80090fb6000c074810d064e336400e8f5320562fa43fa80ab15ba0b6c579401d80123a6c010800306da336419380050fb200243ed80e9021a01345f482db037e2b72002c005003a00841b680e90006022c086830119090016122801d0662057465b802106da03a4001808b003e00140598f2b02ae00d424d808f18ba020c05680b5074a425426c89c0803b0024074802106da000c00f8159003a018c09881571e5600141f0849b071e00d45e9827304de364c0c6401d821a17c4652849b001a0074680401f800600841b680e9021a00240ec8065008e2fa2002c0e9021a002400281d9003e01545f480659aba019202ac0050012007c07481d9000600841b6810d008f05642f88b24803f000c010836d008e026c6414005800600841b680e9021a002400f832719b2001464281af0019007e24d8047006a04341f0801f00aa0034680801d060d01560d58f2b073e425407b401f806a0df400f8fe703563cac0d386b5180a0e7c5ef863b212a07a44dc856b0d1626da002c1a70105000e1228003023e0014010836d01d2002402081a70106056470d4041821a003403b804080070914034802106da0d7c07480551012000c0d3808303d20cd40c2810e8007001401080e9001a00d403c800316d207b203cc005001a00d4074810d1a0204bc05385451d0e105c7228ebb1f310156002803500420db40748055034e01660c88d3880ab001401080e900120034700803b97522c946cb80c2800b001407481d9002b096436e4005817e0084074810d03b20db40ee82ff05ee0024620824500aa09341f18c83000a0fcc1fb840b007611fc06080591b6a07f41338ad7002a2d9c106868680ab07640868ba9028e01540ee81091882033c85d89df03f62cfc06b880905b61e02034c0d7014d019609087fc80b3008407481d9021a000c64282f7064e2fa40048abf17c21f6c16d8b3e80070c9c7228002807f3af4006403184420432010c0e9007e0434010836717e500860788009006228644f5893113b618c4238844f004100fe01f8059022e01a401f805900620914195833501d20434004837d0c4223e4032811e80d300fc02c8117048a0cac19a88f30c7a240202cc24506560cd4004805906fa0194034405981d200c408680591c8601e4081813b02aa335203cc05901d201e404881cd1c2205cc06e4079848a047c048405980d2025c07b810309ce1df407a403f807e0164078406981d2041202cc0e9006227dc122832b066a0434004837d0b621abc32f809d13d500fe48280f11432002412280e906fa0cac19a81770a4216bc35b86830666283c0c48f7b09ce0a9c1008c0b02163c9a018c24506560cd419980e9001200fc0af8059006201a43ec4031850600c405e811f1012043c0c2880480b300fc0048245065603a402c40698fb605dc404810f0a9614841124059866a043437581d917e600c43ec81770976126c2c2805900fa05ec10f863d103100fe074824506662da40758f2b007e))) (q (ReplayFast.packedGroup 5 0x960128e911c6e009c07090bd1c7600a417981f701fd009e0b5802b003e317c8578026803f02cc00f402b9f560114013c131005100960598e911c6e1d5c0958c5f008a007e0a68c350319004e009801b86de0822009c0070286003c36e801305da00840288107017e013c1eb80e50036090c132810100ba38e41bf401b8166035413d401388fe001c36e83890286003c00d82f303ea06e400983888037003c18983110027012405f40078026076c00f8007004a1b72003c01b03b6003c00982f11c6e010c003805f18e5001e007801305e2076c18982f5044638dc02280430036001c038401b803e076c007801305ea0bc4111831300361b7403881f7004a38dc0218e3b008a038c07080d8804b04f41c4401f801e004c17a82f1043a007c00d8071027a2fa455f81f704da02ec102401f801e004c178821d05ea088c5f483b1157e032c09e80a50dee07dc08e401383b6004c00d86dd17d205240e882a90145006e2418cbd16b2056c09f80a100b6376c0b740138026003c06580130dba2fa4010848703a21b746318066802700942898c73003602cc009401b804a144c6398e3702623a4400d80d318be349c85e802718be38dc7488045001e2fa40098e131a7e021c00f81a50341009609890bd004e38bc0124027826238dc748804518be04cc03883b7090500960c3800f05de00940138c5f1c6e3a44022801b17d200ac01781a51a7e04a400f402b83ae12546e48070804f07c40f1802f0609009600782ef1c6e3a4400d80d318be011401281f303150096007802506de01ac2878070804b050424a4023800a002c0b2402183de0e2200ac02108420052010c0210032076400782d31c6e38cc0c3842102a63b1c0d1802316ae2cfc6b180fc80473b6c1d082a5212a26e2010c1d907ae015c012802300b9007e5be817517ad006608780370006202400c86c10b9a1f542978e470fed0076004807102d2032a005c009004e002c010802b021a0edc00e81c3006a3b1c0cd80330405002e013801f000a00b400581571e560be41db8071018a0bcc0fb808702cd002e00f8027000a00b424d80c51eb6043400e81571e56002c03880271fae0edc1c78f59010e12e401c887b17f500e64d182bf022900b624d801f004e0074005800302f20162013c01f000a0074013800d154234d2013c027005a0432013c027005606da019c169064e05ac1ba402d990a009e00f803f0009007600e8027003e01040d380210e22055c7958035013234e2013c561003e007401083dd004e01bc039807508624234093874b001a3c8c69c4027803e007401080350b0a1a4c058802706da3d6c1d14027821a) (q (ReplayFast.packedGroup 4 0x3aac5d1801500210036000800700160764001810d000a05a437580811b6d0006001800101260ba400382ed03a6002c0ec810d000a05a41104001800e38bc00581d9021a2fa40008c848017001c002800f00060034193800b1dbe0edc0e7400b801a002c001801c801b001c009800d1d7a001c0188013806a002c003810d02ae3cac763819b01123ecc85b903d0ac20c1409a81608017002c0078007000600441b6801302ae04640c880351a71004e086800d1d7a0882008c003000e0434103806102de195c05040038006001c0118007021a07646ae86dc801f008c003c1db0036007c0038143001e008422b800f000e007c010802b0286004c00b8da71c6e38cc748802505ce048c3ab80110296390c077802910f6135c0d28170804b0bcc71d80e11a710086009801f002e04c485e8c5f1a71007e00381430dba008400f818305f609cc13a80250392071c17c82fd001e007c003818306220c4c0a1827504e6004c12682d3037a0344089887b074e02145dd81df17a9009600783110026044c042887b175500866db801f8026001c0a1800f0dba00840288d95010a059a009c0270026003c003801b028600940d281431d2238dc016813118be011400f402d97a600ae7d58182804f004c00780070036050c01281a501c242f471d818317a5) (ReplayFast.packedGroup 1 0xc8007000a0034000800700160764001810d17d200240528193157e04f479680cb038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21171 : (runProg 6 (evenMask 217) (s21171,get4 s21171 0) p21171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h106 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s21171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5639 u32 32) u96 96),Z917,Z917⟩,⟨Z1984,(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z1984,Z1984⟩,Z3469⟩,⟨⟨(R u65 Z202 65),Z4995,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R Z5859 u127 127),Z1128,Z1128⟩,(R (R Z2290 u106 106) u107 107),Z3787⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u123 (R u91 Z1386 91) 123),Z7042,(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩,(R u53 Z2721 53),(R Z4119 u127 127)⟩,⟨⟨(R Z676 u46 46),Z5538,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,(R (R Z7387 u64 64) u128 128),Z1712,Z1712⟩,(R Z2910 u128 128),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4856 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5659,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2030,Z3585⟩,⟨⟨(R Z275 u78 78),(R Z5044 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,Z6764,Z1179,Z1179⟩,(R u110 Z2388 110),Z3854⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1471 u61 61),(R (R Z7104 u47 47) u111 111),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u53 Z2755 53),(R Z4252 u127 127)⟩,⟨⟨Z732,(R (R Z5587 u32 32) u96 96),Z732,Z732⟩,⟨(R Z1814 u115 115),(R (R Z7476 u47 47) u111 111),(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z3072,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4893 u78 78) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5724 u107 107) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2076,Z3671⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R (R Z6828 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2560,Z3882⟩,⟨⟨Z602,(R Z5376 u106 106),Z602,Z602⟩,⟨Z1510,(R (R Z7172 u64 64) u128 128),Z1510,Z1510⟩,(R u117 Z2787 117),Z4378⟩,⟨⟨Z758,(R (R (R Z5603 u32 32) u96 96) u115 115),Z758,Z758⟩,⟨(R u68 Z1859 68),(R (R Z7587 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4978 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R (R Z5776 u106 106) u124 124),Z1101,Z1101⟩,(R Z2161 u46 46),Z3735⟩,⟨⟨(R u68 Z378 68),(R Z5177 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R (R Z6916 u64 64) u128 128),Z1310,Z1310⟩,Z2666,Z4055⟩,⟨⟨(R Z646 u78 78),(R (R Z5510 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1567,(R (R Z7306 u64 64) u128 128),Z1567,Z1567⟩,(R u117 Z2848 117),(R (R (R Z4433 u32 32) u96 96) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3372,(R (R (R Z4813 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),Z2007,Z2007⟩,Z3489⟩,⟨⟨(R u65 Z212 65),Z5005,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z5866 u115 115) u124 124),Z1137,Z1137⟩,(R (R Z2294 u106 106) u124 124),Z3809⟩,⟨⟨Z493,(R Z5259 u107 107),Z493,Z493⟩,⟨Z1409,Z7058,Z1409,Z1409⟩,(R u53 Z2729 53),Z4142⟩,⟨⟨Z706,(R (R Z5542 u106 106) u107 107),Z706,Z706⟩,⟨Z1726,(R (R Z7422 u64 64) u128 128),Z1726,Z1726⟩,(R u57 Z2928 57),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4864 u78 78) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z5684 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2044,Z3593⟩,⟨⟨Z281,(R Z5053 u127 127),Z281,Z281⟩,⟨Z1183,Z6774,Z1183,Z1183⟩,(R u110 (R (R Z2399 u78 78) u106 106) 110),Z3861⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R (R Z7134 u47 47) u111 111),Z1481,Z1481⟩,(R u53 Z2759 53),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z737,(R (R Z5591 u32 32) u96 96),Z737,Z737⟩,⟨(R u4 Z1822 4),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z3076 u59 59),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5745 u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2080,Z3684⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),(R (R Z6853 u47 47) u111 111),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2582 u49 49),Z3886⟩,⟨⟨Z609,(R (R Z5387 u107 107) u124 124),Z609,Z609⟩,⟨Z1520,(R (R Z7199 u47 47) u111 111),Z1520,Z1520⟩,(R u53 Z2807 53),(R Z4388 u107 107)⟩,⟨⟨Z773,(R (R (R Z5607 u32 32) u96 96) u127 127),Z773,Z773⟩,⟨(R u68 Z1864 68),(R (R Z7609 u47 47) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3321,(R (R Z4741 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1110,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1110,Z1110⟩,(R (R Z2212 u47 47) u59 59),Z3741⟩,⟨⟨(R u65 Z415 65),Z5200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z6941,Z1326,Z1326⟩,Z2674,Z4068⟩,⟨⟨(R Z650 u78 78),(R (R Z5514 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1574 u27 27) u32 32),Z7333,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2869,(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z864,(R (R (R Z5623 u32 32) u96 96) u107 107),Z864,Z864⟩,⟨(R Z1948 u46 46),(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3415,(R (R Z4817 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4841 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2016,Z3534⟩,⟨⟨(R u65 Z219 65),(R (R Z5020 u106 106) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R Z6730 u64 64) u128 128),Z1163,Z1163⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3828⟩,⟨⟨(R u91 Z531 91),Z5290,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1422 91),(R (R Z7067 u64 64) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u117 Z2740 117),Z4182⟩,⟨⟨Z711,(R (R Z5558 u107 107) u127 127),Z711,Z711⟩,⟨(R Z1762 u106 106),(R (R Z7443 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2949 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4873 u78 78) u107 107) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5708 u106 106) u107 107),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2061,Z3601⟩,⟨⟨Z317,(R (R Z5075 u32 32) u96 96),Z317,Z317⟩,⟨Z1192,Z6783,Z1192,Z1192⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3874⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7150,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2763 53),Z4290⟩,⟨⟨Z745,(R (R (R Z5595 u32 32) u96 96) u124 124),Z745,Z745⟩,⟨(R u4 Z1833 4),(R (R Z7509 u47 47) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),Z4634⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4924 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R (R Z5753 u106 106) u107 107),Z1087,Z1087⟩,(R u57 Z2089 57),Z3710⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z6873 u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2608 u113 113) u122 122),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z624,Z5404,Z624,Z624⟩,⟨Z1535,(R (R Z7254 u47 47) u111 111),Z1535,Z1535⟩,(R u53 Z2817 53),(R Z4420 u127 127)⟩,⟨⟨Z791,(R (R (R Z5611 u32 32) u96 96) u106 106),Z791,Z791⟩,⟨(R u53 Z1885 53),(R (R Z7630 u47 47) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3337,(R (R Z4748 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R (R Z5813 u107 107) u127 127),Z1118,Z1118⟩,Z2245,Z3762⟩,⟨⟨Z446,(R (R Z5235 u32 32) u96 96),Z446,Z446⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z6970 u64 64) u128 128),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2680,Z4080⟩,⟨⟨Z657,(R (R (R Z5518 u32 32) u96 96) u124 124),Z657,Z657⟩,⟨Z1593,(R (R Z7359 u47 47) u111 111),Z1593,Z1593⟩,(R Z2883 u64 64),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z895,(R (R Z5628 u32 32) u96 96),Z895,Z895⟩,⟨(R u110 Z1959 110),(R (R Z7788 u47 47) u111 111),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3427,(R (R Z4825 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4848 u78 78) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2026,Z3563⟩,⟨⟨Z249,Z5032,Z249,Z249⟩,⟨Z1175,Z6736,Z1175,Z1175⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3833⟩,⟨⟨(R u4 Z551 4),(R Z5339 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z7077,Z1450,Z1450⟩,(R u117 Z2751 117),(R Z4214 u106 106)⟩,⟨⟨Z719,(R Z5576 u127 127),Z719,Z719⟩,⟨Z1776,Z7456,Z1776,Z1776⟩,(R u57 Z2953 57),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4879 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5717 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2068,Z3620⟩,⟨⟨Z330,(R Z5114 u127 127),Z330,Z330⟩,⟨Z1211,(R (R Z6815 u47 47) u111 111),Z1211,Z1211⟩,(R u110 Z2493 110),Z3878⟩,⟨⟨(R u68 Z590 68),(R Z5363 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,(R (R Z7162 u64 64) u128 128),Z1506,Z1506⟩,(R u117 Z2783 117),(R Z4311 u127 127)⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5599 u32 32) u96 96) u107 107),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1851 68),(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4686⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4948,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R Z5764 u106 106),Z1097,Z1097⟩,Z2138,Z3719⟩,⟨⟨(R u68 Z371 68),(R Z5153 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R (R Z6883 u64 64) u128 128),Z1296,Z1296⟩,Z2623,(R Z4026 u78 78)⟩,⟨⟨Z640,(R Z5414 u127 127),Z640,Z640⟩,⟨(R (R Z1550 u78 78) u96 96),Z7295,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2821 53),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u117 Z1907 117),(R (R Z7649 u47 47) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3353,(R (R (R Z4771 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4990 u32 32) u96 96) u127 127),Z175,Z175⟩,⟨Z1124,(R (R Z5831 u115 115) u127 127),Z1124,Z1124⟩,Z2254,Z3778⟩,⟨⟨Z461,(R (R Z5239 u32 32) u96 96),Z461,Z461⟩,⟨(R u123 (R u91 Z1374 91) 123),(R (R Z7006 u47 47) u111 111),(R u123 (R u91 Z1374 91) 123),(R u123 (R u91 Z1374 91) 123)⟩,(R (R Z2714 u115 115) u124 124),(R Z4103 u115 115)⟩,⟨⟨Z664,(R Z5522 u106 106),Z664,Z664⟩,⟨(R u65 Z1689 65),(R (R Z7369 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2906 u128 128),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨Z911,(R (R (R Z5635 u32 32) u96 96) u124 124),Z911,Z911⟩,⟨(R u110 Z1968 110),(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3455,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1998 u47 47),(R (R Z7834 u47 47) u111 111),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3470⟩,⟨⟨(R u65 Z206 65),Z4998,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R Z5860 u124 124),Z1129,Z1129⟩,(R (R (R Z2291 u106 106) u107 107) u124 124),Z3789⟩,⟨⟨(R Z490 u106 106),(R (R Z5245 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z7050 u47 47) u111 111),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,(R u53 Z2724 53),(R Z4120 u127 127)⟩,⟨⟨(R Z677 u46 46),(R Z5539 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1717,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),Z1717,Z1717⟩,(R Z2911 u128 128),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4857 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z5663 u106 106) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2032,Z3586⟩,⟨⟨(R Z276 u78 78),(R Z5046 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,Z6766,Z1180,Z1180⟩,(R u110 (R (R Z2396 u78 78) u106 106) 110),Z3858⟩,⟨⟨(R u4 Z563 4),(R (R Z5344 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1472 u61 61),Z7108,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u53 Z2756 53),Z4258⟩,⟨⟨Z733,(R (R (R Z5588 u32 32) u96 96) u106 106),Z733,Z733⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z7478 u64 64) u128 128),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R (R Z3073 u59 59) u64 64),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z5728,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2077,Z3674⟩,⟨⟨(R u4 Z339 4),(R (R Z5119 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1230 u96 96),(R (R Z6838 u64 64) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2573,Z3883⟩,⟨⟨Z603,(R Z5378 u106 106),Z603,Z603⟩,⟨Z1517,Z7178,Z1517,Z1517⟩,(R u117 Z2788 117),Z4380⟩,⟨⟨Z760,(R (R Z5604 u32 32) u96 96),Z760,Z760⟩,⟨(R u68 Z1860 68),(R (R Z7594 u47 47) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R (R Z3237 u47 47) u59 59) u61 61),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4979 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R (R (R Z5782 u106 106) u115 115) u127 127),Z1102,Z1102⟩,Z2191,Z3737⟩,⟨⟨(R u68 Z379 68),(R (R Z5186 u115 115) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,Z6927,Z1313,Z1313⟩,Z2667,Z4056⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1568,(R (R Z7319 u64 64) u128 128),Z1568,Z1568⟩,(R (R Z2857 u115 115) u127 127),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R (R Z7732 u64 64) u128 128),Z1924,Z1924⟩,Z3373,(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4838 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R (R (R Z5644 u32 32) u96 96) u115 115) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2009,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z2009,Z2009⟩,Z3527⟩,⟨⟨(R u65 Z213 65),Z5008,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1140,(R (R (R Z5867 u115 115) u124 124) u127 127),Z1140,Z1140⟩,Z2295,Z3823⟩,⟨⟨Z500,(R Z5265 u124 124),Z500,Z500⟩,⟨Z1410,Z7059,Z1410,Z1410⟩,(R u53 Z2735 53),(R Z4150 u106 106)⟩,⟨⟨Z707,(R Z5547 u106 106),Z707,Z707⟩,⟨Z1729,Z7424,Z1729,Z1729⟩,(R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5701 u115 115) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2052,Z3594⟩,⟨⟨Z301,(R (R Z5055 u124 124) u127 127),Z301,Z301⟩,⟨Z1185,(R (R Z6776 u47 47) u111 111),Z1185,Z1185⟩,(R u110 (R (R Z2400 u78 78) u106 106) 110),Z3866⟩,⟨⟨(R u68 Z577 68),(R (R Z5348 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z7136 u64 64) u128 128),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2760 53),Z4266⟩,⟨⟨Z739,(R (R Z5592 u32 32) u96 96),Z739,Z739⟩,⟨(R u4 Z1825 4),(R (R Z7488 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3158,(R (R Z4612 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4903 u78 78) u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R (R Z5746 u115 115) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2081,Z3696⟩,⟨⟨(R u4 Z351 4),(R (R Z5123 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),(R (R Z6855 u64 64) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2585 u49 49),(R Z3986 u78 78)⟩,⟨⟨Z615,(R (R Z5389 u107 107) u127 127),Z615,Z615⟩,⟨(R Z1521 u32 32),(R (R Z7201 u64 64) u128 128),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u53 Z2808 53),Z4406⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R (R Z7615 u47 47) u111 111),Z1871,Z1871⟩,Z3323,(R (R Z4742 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4983 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5788 u106 106) u127 127),Z1113,Z1113⟩,(R Z2213 u59 59),Z3756⟩,⟨⟨(R u65 Z418 65),(R (R Z5222 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z6943 u47 47) u111 111),Z1328,Z1328⟩,Z2675,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z653,(R (R Z5515 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1579 u27 27),(R (R Z7342 u64 64) u128 128),(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2878,(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z879,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),Z879,Z879⟩,⟨(R Z1949 u46 46),(R (R Z7773 u47 47) u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3417,(R Z4818 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4845 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5648 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2022,Z3546⟩,⟨⟨Z228,(R Z5025 u107 107),Z228,Z228⟩,⟨Z1164,Z6732,Z1164,Z1164⟩,(R (R Z2320 u46 46) u61 61),Z3829⟩,⟨⟨(R Z541 u107 107),(R Z5305 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1423 91),Z7070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u117 Z2741 117),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z713,Z5559,Z713,Z713⟩,⟨(R Z1764 u106 106),Z7444,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u57 Z2950 57),(R Z4549 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4874 u78 78) u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5709 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2062,Z3609⟩,⟨⟨Z327,Z5084,Z327,Z327⟩,⟨(R Z1203 u32 32),(R (R Z6790 u47 47) u111 111),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3875⟩,⟨⟨(R u68 Z586 68),(R Z5353 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z7151 u64 64) u128 128),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u117 Z2780 117),(R Z4294 u115 115)⟩,⟨⟨Z748,(R (R Z5596 u32 32) u96 96),Z748,Z748⟩,⟨(R u4 Z1836 4),(R (R Z7528 u47 47) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4936 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5757 u106 106) u107 107),Z1088,Z1088⟩,(R u57 Z2095 57),Z3712⟩,⟨⟨(R u68 Z365 68),(R Z5128 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z6875 u47 47) u111 111),Z1288,Z1288⟩,(R Z2609 u113 113),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩,⟨⟨Z637,(R Z5405 u124 124),Z637,Z637⟩,⟨Z1544,(R (R Z7262 u47 47) u111 111),Z1544,Z1544⟩,(R u53 Z2818 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z793,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z793,Z793⟩,⟨(R u117 Z1900 117),(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3341,(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4987 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R (R (R Z5815 u107 107) u124 124) u127 127),Z1119,Z1119⟩,Z2248,Z3763⟩,⟨⟨Z452,(R (R Z5236 u32 32) u96 96),Z452,Z452⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z6991 u64 64) u128 128),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2704,(R Z4084 u106 106)⟩,⟨⟨Z658,(R (R Z5519 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1596 91),(R (R Z7361 u64 64) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2892,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨Z899,(R (R (R Z5629 u32 32) u96 96) u124 124),Z899,Z899⟩,⟨(R u110 Z1961 110),(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3428,(R (R (R Z4826 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4849 u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2027 u111 111),Z3566⟩,⟨⟨Z250,(R Z5035 u127 127),Z250,Z250⟩,⟨Z1176,Z6738,Z1176,Z1176⟩,(R u110 Z2376 110),Z3835⟩,⟨⟨(R u4 Z555 4),(R (R Z5340 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1459,(R (R Z7079 u47 47) u111 111),Z1459,Z1459⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4220 u107 107)⟩,⟨⟨Z722,(R Z5583 u127 127),Z722,Z722⟩,⟨Z1782,(R (R Z7458 u47 47) u111 111),Z1782,Z1782⟩,(R u57 Z2954 57),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4880 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5719 u107 107),(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2070,Z3625⟩,⟨⟨Z332,(R (R Z5115 u32 32) u96 96),Z332,Z332⟩,⟨Z1212,Z6819,Z1212,Z1212⟩,(R u110 Z2495 110),Z3879⟩,⟨⟨(R u68 Z592 68),(R Z5364 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,(R (R Z7164 u47 47) u111 111),Z1507,Z1507⟩,(R u117 Z2784 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R Z755 u111 111),(R (R Z5600 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1853 68),(R (R Z7566 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4714⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4951 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z5767 u106 106) u127 127),Z1098,Z1098⟩,Z2151,Z3721⟩,⟨⟨(R u68 Z372 68),(R (R Z5156 u106 106) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,(R (R Z6898 u47 47) u111 111),Z1300,Z1300⟩,(R (R Z2634 u49 49) u59 59),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z641,(R (R Z5416 u124 124) u127 127),Z641,Z641⟩,⟨(R Z1551 u78 78),Z7297,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u53 Z2822 53),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u117 Z1909 117),(R (R Z7657 u47 47) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3355,(R (R (R Z4786 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4991,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R Z5836 u124 124) u127 127),Z1125,Z1125⟩,Z2258,Z3780⟩,⟨⟨Z462,(R (R Z5240 u32 32) u96 96),Z462,Z462⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R Z7008 u64 64) u128 128),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,(R (R Z2716 u115 115) u124 124),Z4108⟩,⟨⟨Z666,(R Z5529 u124 124),Z666,Z666⟩,⟨(R u65 Z1692 65),(R (R Z7374 u47 47) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2907 u128 128),(R (R (R Z4457 u32 32) u96 96) u124 124)⟩,⟨⟨Z913,(R (R Z5636 u32 32) u96 96),Z913,Z913⟩,⟨(R u110 Z1970 110),(R (R Z7817 u64 64) u128 128),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3456,(R (R (R Z4830 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R (R Z5641 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2001 u47 47),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3471⟩,⟨⟨(R u65 Z207 65),(R Z4999 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z5861 u124 124) u127 127),Z1134,Z1134⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3801⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z7053,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R u53 Z2725 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R Z678 u46 46),Z5540,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1718,(R (R Z7397 u64 64) u128 128),Z1718,Z1718⟩,(R u57 Z2917 57),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4858 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2033,Z3589⟩,⟨⟨(R Z279 u78 78),(R (R Z5048 u115 115) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z6767,Z1181,Z1181⟩,(R u110 (R (R Z2397 u78 78) u106 106) 110),Z3859⟩,⟨⟨(R u4 Z564 4),(R (R Z5345 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1473 u61 61),(R (R Z7117 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u53 Z2757 53),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z734,(R (R (R Z5589 u32 32) u96 96) u107 107),Z734,Z734⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z7480 u47 47) u111 111),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R (R Z3074 u59 59) u64 64),(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4899 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5731 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2078,Z3675⟩,⟨⟨(R u4 Z345 4),(R (R Z5120 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1231,(R (R Z6845 u47 47) u111 111),Z1231,Z1231⟩,Z2576,Z3884⟩,⟨⟨Z605,(R (R Z5379 u106 106) u124 124),Z605,Z605⟩,⟨Z1518,(R (R Z7187 u64 64) u128 128),Z1518,Z1518⟩,(R u117 Z2789 117),(R Z4382 u106 106)⟩,⟨⟨Z762,(R (R (R Z5605 u32 32) u96 96) u124 124),Z762,Z762⟩,⟨(R u68 Z1862 68),(R (R Z7602 u47 47) u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3317,(R (R (R Z4738 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4980 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1104,(R (R Z5783 u106 106) u124 124),Z1104,Z1104⟩,Z2198,Z3738⟩,⟨⟨(R u1 Z389 1),(R (R Z5191 u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1314,(R (R Z6929 u47 47) u111 111),Z1314,Z1314⟩,Z2668,Z4058⟩,⟨⟨(R Z648 u78 78),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1569,(R (R Z7329 u47 47) u111 111),Z1569,Z1569⟩,Z2859,(R (R (R Z4435 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R (R Z7738 u47 47) u111 111),Z1937,Z1937⟩,Z3412,(R Z4815 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4839 u78 78) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2010,Z3530⟩,⟨⟨(R u65 Z214 65),(R Z5011 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R (R Z5868 u115 115) u127 127),Z1158,Z1158⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3826⟩,⟨⟨(R Z514 u27 27),Z5266,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7062,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z4158⟩,⟨⟨Z708,(R (R Z5550 u106 106) u127 127),Z708,Z708⟩,⟨Z1734,(R (R Z7433 u64 64) u128 128),Z1734,Z1734⟩,(R u57 Z2947 57),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5704 u127 127),Z1023,Z1023⟩,Z2058,Z3595⟩,⟨⟨Z315,(R Z5056 u127 127),Z315,Z315⟩,⟨Z1186,(R (R Z6778 u64 64) u128 128),Z1186,Z1186⟩,Z2454,Z3868⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7142 u47 47) u111 111),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2761 53),(R Z4274 u106 106)⟩,⟨⟨Z742,(R (R (R Z5593 u32 32) u96 96) u115 115),Z742,Z742⟩,⟨(R u4 Z1827 4),Z7492,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4908 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5751 u124 124) u127 127),Z1076,Z1076⟩,Z2082,Z3707⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R Z6862 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2602,(R Z3988 u78 78)⟩,⟨⟨Z620,Z5393,Z620,Z620⟩,⟨Z1531,(R (R Z7226 u64 64) u128 128),Z1531,Z1531⟩,(R u53 Z2809 53),Z4408⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z7620 u47 47) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3331,(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4984 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z5794 u107 107),Z1114,Z1114⟩,Z2242,Z3758⟩,⟨⟨(R u65 Z424 65),Z5224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R (R Z6945 u64 64) u128 128),Z1331,Z1331⟩,Z2677,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z654,(R (R (R Z5516 u32 32) u96 96) u115 115),Z654,Z654⟩,⟨(R u91 Z1590 91),(R (R Z7352 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2880 u64 64),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5626 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1950 u46 46),(R (R Z7779 u47 47) u111 111),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3422,(R Z4819 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4846 u78 78) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2024 u111 111),Z3548⟩,⟨⟨Z243,(R (R Z5028 u107 107) u127 127),Z243,Z243⟩,⟨Z1165,Z6733,Z1165,Z1165⟩,(R (R Z2321 u47 47) u61 61),Z3830⟩,⟨⟨Z546,(R (R Z5327 u32 32) u96 96),Z546,Z546⟩,⟨(R (R Z1446 u96 96) u124 124),Z7071,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u117 Z2744 117),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z716,(R Z5565 u127 127),Z716,Z716⟩,⟨Z1765,(R (R Z7450 u47 47) u111 111),Z1765,Z1765⟩,(R u57 Z2951 57),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5715 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2064,Z3611⟩,⟨⟨Z328,(R Z5087 u127 127),Z328,Z328⟩,⟨(R Z1208 u32 32),(R (R Z6792 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3876⟩,⟨⟨(R u68 Z587 68),Z5359,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,(R (R Z7155 u47 47) u111 111),Z1500,Z1500⟩,(R u117 Z2781 117),(R Z4302 u124 124)⟩,⟨⟨Z752,(R (R (R Z5597 u32 32) u96 96) u127 127),Z752,Z752⟩,⟨(R u4 Z1838 4),(R (R Z7530 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z3183 u46 46) u61 61),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4939 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,(R (R Z5759 u106 106) u107 107),Z1090,Z1090⟩,(R u57 Z2100 57),Z3713⟩,⟨⟨(R u68 Z366 68),(R Z5135 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R (R Z6877 u64 64) u128 128),Z1290,Z1290⟩,(R (R Z2610 u113 113) u122 122),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z638,(R Z5407 u127 127),Z638,Z638⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z7264 u64 64) u128 128),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2819 53),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z7632 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3351,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,(R (R Z5816 u107 107) u127 127),Z1122,Z1122⟩,Z2250,Z3775⟩,⟨⟨Z453,(R (R (R Z5237 u32 32) u96 96) u106 106),Z453,Z453⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z6998 u47 47) u111 111),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2705,(R Z4088 u107 107)⟩,⟨⟨Z660,(R (R (R Z5520 u32 32) u96 96) u127 127),Z660,Z660⟩,⟨(R (R Z1603 u96 96) u127 127),Z7365,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2895,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨Z901,(R (R Z5630 u32 32) u96 96),Z901,Z901⟩,⟨(R u110 Z1964 110),(R (R Z7802 u64 64) u128 128),(R u110 Z1964 110),(R u110 Z1964 110)⟩,Z3441,(R (R (R Z4827 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4851 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5653 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2028 u111 111),Z3581⟩,⟨⟨Z254,Z5038,Z254,Z254⟩,⟨Z1177,(R (R Z6745 u47 47) u111 111),Z1177,Z1177⟩,(R u110 Z2377 110),Z3837⟩,⟨⟨(R u4 Z557 4),(R (R Z5341 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1469 u61 61),(R (R Z7081 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2753,Z4223⟩,⟨⟨(R Z729 u47 47),(R (R Z5585 u124 124) u127 127),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1787,(R (R Z7460 u64 64) u128 128),Z1787,Z1787⟩,(R u57 Z2955 57),(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4881 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5722 u107 107) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2072,Z3635⟩,⟨⟨Z333,(R (R Z5116 u32 32) u96 96),Z333,Z333⟩,⟨Z1215,Z6824,Z1215,Z1215⟩,Z2498,Z3880⟩,⟨⟨Z595,(R Z5372 u127 127),Z595,Z595⟩,⟨Z1508,(R (R Z7166 u64 64) u128 128),Z1508,Z1508⟩,(R u117 Z2785 117),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R Z756 u111 111),(R (R Z5601 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1854 68),(R (R Z7577 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4716⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4966 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R (R Z5773 u106 106) u127 127),Z1099,Z1099⟩,(R Z2157 u46 46),Z3727⟩,⟨⟨(R u68 Z373 68),(R (R Z5164 u107 107) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R (R Z6900 u64 64) u128 128),Z1302,Z1302⟩,(R (R Z2635 u49 49) u59 59),(R Z4042 u78 78)⟩,⟨⟨Z644,(R Z5417 u127 127),Z644,Z644⟩,⟨(R (R Z1552 u78 78) u96 96),Z7302,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u117 Z2835 117),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z5617 u32 32) u96 96) u107 107),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1911 117),(R (R Z7681 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3357,(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4992 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1126,(R Z5855 u115 115),Z1126,Z1126⟩,Z2264,Z3782⟩,⟨⟨Z464,(R (R Z5241 u32 32) u96 96),Z464,Z464⟩,⟨(R u123 (R u91 Z1377 91) 123),(R (R Z7028 u47 47) u111 111),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,(R (R Z2717 u115 115) u124 124),Z4116⟩,⟨⟨Z669,(R Z5532 u106 106),Z669,Z669⟩,⟨(R u65 Z1698 65),(R (R Z7376 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2908,(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨Z914,(R (R (R Z5637 u32 32) u96 96) u127 127),Z914,Z914⟩,⟨Z1973,(R (R Z7824 u47 47) u111 111),Z1973,Z1973⟩,Z3458,(R (R (R Z4831 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z966 u115 115),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z2003 u47 47),(R (R Z7842 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3472⟩,⟨⟨(R u65 Z208 65),(R Z5001 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z5865 u115 115) u127 127),Z1135,Z1135⟩,(R (R Z2293 u107 107) u124 124),Z3806⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5248 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,Z7055,Z1394,Z1394⟩,(R u53 Z2728 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z705,(R Z5541 u127 127),Z705,Z705⟩,⟨Z1724,(R (R Z7420 u47 47) u111 111),Z1724,Z1724⟩,(R u57 Z2918 57),(R (R (R Z4465 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4859 u78 78) u106 106) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z5671 u106 106) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2038,Z3591⟩,⟨⟨(R Z280 u78 78),(R (R Z5050 u115 115) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z6769,Z1182,Z1182⟩,(R u110 (R Z2398 u78 78) 110),Z3860⟩,⟨⟨(R u4 Z566 4),(R (R Z5346 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,Z7123,Z1476,Z1476⟩,(R u53 Z2758 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z736,(R (R Z5590 u32 32) u96 96),Z736,Z736⟩,⟨Z1818,(R (R Z7482 u64 64) u128 128),Z1818,Z1818⟩,(R (R Z3075 u59 59) u64 64),(R (R Z4588 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4900 u78 78) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5737 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2079,Z3677⟩,⟨⟨(R u4 Z346 4),(R (R Z5121 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R (R Z6847 u64 64) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2581 u49 49),Z3885⟩,⟨⟨Z607,(R (R Z5381 u106 106) u127 127),Z607,Z607⟩,⟨Z1519,Z7192,Z1519,Z1519⟩,Z2806,(R Z4384 u106 106)⟩,⟨⟨Z771,(R (R Z5606 u32 32) u96 96),Z771,Z771⟩,⟨(R u68 Z1863 68),(R (R Z7604 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3319,(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R (R Z5785 u106 106) u127 127),Z1105,Z1105⟩,(R (R Z2210 u47 47) u59 59),Z3739⟩,⟨⟨(R u1 Z392 1),(R (R Z5195 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,(R (R Z6931 u64 64) u128 128),Z1325,Z1325⟩,Z2671,Z4067⟩,⟨⟨(R Z649 u78 78),(R (R Z5513 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1573,(R (R Z7331 u64 64) u128 128),Z1573,Z1573⟩,Z2865,(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1945 u46 46),(R (R Z7762 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3413,(R (R Z4816 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4840 u78 78) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2013,Z3531⟩,⟨⟨(R u65 Z218 65),(R Z5017 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R Z5871 u127 127),Z1161,Z1161⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3827⟩,⟨⟨(R u91 Z525 91),(R Z5273 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1420 u32 32),(R (R Z7065 u47 47) u111 111),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2737 117),Z4166⟩,⟨⟨Z710,(R Z5557 u107 107),Z710,Z710⟩,⟨(R Z1760 u106 106),Z7439,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u57 Z2948 57),Z4487⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4872 u78 78) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5706 u124 124) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2059,Z3596⟩,⟨⟨Z316,(R (R Z5060 u32 32) u96 96),Z316,Z316⟩,⟨Z1189,Z6781,Z1189,Z1189⟩,Z2472,Z3873⟩,⟨⟨(R u68 Z581 68),(R (R Z5350 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u125 125),(R (R Z7144 u64 64) u128 128),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u53 Z2762 53),Z4282⟩,⟨⟨Z743,(R (R Z5594 u32 32) u96 96),Z743,Z743⟩,⟨(R u4 Z1831 4),(R (R Z7498 u47 47) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z3180 u61 61) u64 64),Z4626⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4920 u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1082,(R Z5752 u127 127),Z1082,Z1082⟩,(R u57 Z2086 57),Z3708⟩,⟨⟨(R u4 Z353 4),(R (R Z5125 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),(R (R Z6866 u47 47) u111 111),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2607 u113 113) u122 122),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨Z621,(R Z5394 u124 124),Z621,Z621⟩,⟨Z1533,Z7248,Z1533,Z1533⟩,(R u53 Z2810 53),(R Z4419 u127 127)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1879 53),(R (R Z7624 u47 47) u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3333,(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4985 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R (R Z5795 u107 107) u127 127),Z1116,Z1116⟩,Z2243,Z3759⟩,⟨⟨Z440,(R Z5225 u106 106),Z440,Z440⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z6958 u64 64) u128 128),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2678,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z655,(R (R Z5517 u32 32) u96 96),Z655,Z655⟩,⟨(R u91 Z1591 91),Z7353,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2881 u64 64),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z885,(R (R (R Z5627 u32 32) u96 96) u115 115),Z885,Z885⟩,⟨Z1957,(R (R Z7784 u47 47) u111 111),Z1957,Z1957⟩,Z3424,(R (R Z4823 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4847 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2025 u111 111),Z3550⟩,⟨⟨Z248,Z5029,Z248,Z248⟩,⟨Z1169,Z6735,Z1169,Z1169⟩,(R u110 Z2330 110),Z3832⟩,⟨⟨(R u4 Z548 4),Z5336,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z7072,Z1447,Z1447⟩,(R u117 Z2745 117),Z4212⟩,⟨⟨Z717,(R Z5571 u127 127),Z717,Z717⟩,⟨Z1773,(R (R Z7452 u64 64) u128 128),Z1773,Z1773⟩,(R u57 Z2952 57),(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4876 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5716 u106 106) u127 127),(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2065,Z3613⟩,⟨⟨Z329,(R (R Z5102 u32 32) u96 96),Z329,Z329⟩,⟨Z1209,(R (R Z6803 u47 47) u111 111),Z1209,Z1209⟩,(R u110 Z2491 110),Z3877⟩,⟨⟨(R u68 Z589 68),(R Z5362 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,(R (R Z7160 u47 47) u111 111),Z1505,Z1505⟩,(R u117 Z2782 117),(R Z4309 u127 127)⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1848 68),(R (R Z7536 u47 47) u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u110 Z3204 110),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4941,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1093,Z1093⟩,(R u57 Z2102 57),Z3718⟩,⟨⟨(R u68 Z367 68),(R Z5149 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z1291,Z1291⟩,(R (R Z2611 u113 113) u122 122),(R Z4018 u78 78)⟩,⟨⟨Z639,(R (R Z5411 u115 115) u127 127),Z639,Z639⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2820 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z806 u78 78),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u117 Z1905 117),(R (R Z7642 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3352,(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4989 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R Z5828 u115 115),Z1123,Z1123⟩,Z2252,Z3776⟩,⟨⟨Z459,(R (R (R Z5238 u32 32) u96 96) u107 107),Z459,Z459⟩,⟨(R u91 Z1373 91),Z7004,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2713 u115 115) u124 124),Z4098⟩,⟨⟨Z663,Z5521,Z663,Z663⟩,⟨(R Z1680 u49 49),(R (R Z7367 u47 47) u111 111),(R Z1680 u49 49),(R Z1680 u49 49)⟩,Z2901,(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z908,(R (R (R Z5631 u32 32) u96 96) u127 127),Z908,Z908⟩,⟨(R u110 Z1965 110),(R (R Z7811 u64 64) u128 128),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3451,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4855 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5654 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2029 u111 111),Z3582⟩,⟨⟨Z264,(R Z5042 u115 115),Z264,Z264⟩,⟨Z1178,(R (R Z6747 u64 64) u128 128),Z1178,Z1178⟩,(R u110 Z2382 110),Z3840⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1470 u61 61),(R (R Z7094 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u53 Z2754 53),Z4240⟩,⟨⟨(R Z731 u47 47),(R Z5586 u127 127),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1813 u107 107),(R (R Z7471 u47 47) u111 111),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2956 57),(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4882 u78 78) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5723 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2073,Z3644⟩,⟨⟨Z334,(R (R (R Z5117 u32 32) u96 96) u106 106),Z334,Z334⟩,⟨Z1218,(R (R Z6826 u47 47) u111 111),Z1218,Z1218⟩,(R (R Z2505 u111 111) u128 128),Z3881⟩,⟨⟨Z599,(R Z5374 u106 106),Z599,Z599⟩,⟨Z1509,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z1509,Z1509⟩,(R u117 Z2786 117),Z4374⟩,⟨⟨(R Z757 u111 111),(R (R Z5602 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1857 68),(R (R Z7585 u47 47) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4972,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R Z5775 u106 106),Z1100,Z1100⟩,(R Z2159 u46 46),Z3733⟩,⟨⟨(R u68 Z377 68),(R Z5169 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R (R Z6914 u47 47) u111 111),Z1305,Z1305⟩,(R (R Z2639 u49 49) u59 59),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨Z645,(R (R Z5509 u32 32) u96 96),Z645,Z645⟩,⟨Z1553,(R (R Z7304 u47 47) u111 111),Z1553,Z1553⟩,(R u117 Z2836 117),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3359,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4993 u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5856 u115 115) u127 127),Z1127,Z1127⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3784⟩,⟨⟨(R Z487 u78 78),(R (R Z5243 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1384 91),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2718 u124 124),(R Z4118 u127 127)⟩,⟨⟨(R Z675 u46 46),Z5534,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z7380 u47 47) u111 111),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2909 u128 128),(R (R (R Z4459 u32 32) u96 96) u124 124)⟩,⟨⟨Z916,(R (R (R Z5638 u32 32) u96 96) u115 115),Z916,Z916⟩,⟨Z1977,(R (R Z7826 u64 64) u128 128),Z1977,Z1977⟩,Z3465,(R (R (R Z4832 u32 32) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21171 ok21171)
