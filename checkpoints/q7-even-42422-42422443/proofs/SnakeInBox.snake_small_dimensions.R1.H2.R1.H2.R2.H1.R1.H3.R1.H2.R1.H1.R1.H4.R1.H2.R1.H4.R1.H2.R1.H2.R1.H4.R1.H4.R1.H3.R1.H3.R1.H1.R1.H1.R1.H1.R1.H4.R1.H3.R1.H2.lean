import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s16916 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080989262411497524) (lf 90119) (lf 90119)) (node (lf 26941189349391) (lf 666609712812425228) (lf 26941189349391) (lf 26941189349391)) (lf 1958115) (lf 3359103)) (node (node (lf 774698310208405636) (lf 119860458373196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1548349) (lf 7231817309306648477710) (lf 1548349) (lf 1548349)) (lf 2023669) (lf 102263641784378)) (node (node (lf 102815008776339) (lf 1026940568519524438) (lf 102815008776339) (lf 102815008776339)) (node (lf 14698537163) (lf 693636812161368086) (lf 14698537163) (lf 14698537163)) (lf 140204511772910) (lf 442396)) (node (node (lf 1351717) (lf 1022407285701640218) (lf 1351717) (lf 1351717)) (node (lf 69825364451415) (lf 104459779162144) (lf 69825364451415) (lf 69825364451415)) (lf 3293509) (lf 11543167020))) (node (node (node (lf 1597587) (lf 16912449590) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 693631314603229196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8389500973) (lf 113258623778844)) (node (node (lf 7600842271574514024582) (lf 16107044950) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638576148527) (lf 846754801445732366) (lf 34638576148527) (lf 34638576148527)) (lf 8389566517) (lf 981896877879017548)) (node (node (lf 51129237069845) (lf 9372026978707803340900) (lf 51129237069845) (lf 51129237069845)) (node (lf 52232104501263) (lf 82469546557462) (lf 52232104501263) (lf 52232104501263)) (lf 3326217) (lf 1080977167783411740)) (node (node (lf 8486285992611741450374) (lf 124805576376356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57731139018789) (lf 108862791794726) (lf 57731139018789) (lf 57731139018789)) (lf 3391835) (lf 102266258800686))) (node (node (node (lf 1237127) (lf 1135032458745249846) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 96766418878476) (lf 3959873587) (lf 3959873587)) (lf 7449927759) (lf 918828890909671468)) (node (node (lf 10134659219) (lf 15436021862) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 693635710233821204) (lf 4765294659) (lf 4765294659)) (lf 17114783975) (lf 119855693643862)) (node (node (lf 18144022454287) (lf 1044959917515800588) (lf 18144022454287) (lf 18144022454287)) (node (lf 6107619411) (lf 84666153697306) (lf 6107619411) (lf 6107619411)) (lf 3326231) (lf 95668115193886)) (node (node (lf 15637749925) (lf 124806381666352) (lf 15637749925) (lf 15637749925)) (node (lf 9076870068535266394310) (lf 15570108472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083) (lf 927837188803641390))) (node (node (node (lf 1812045835) (lf 927843785873408058) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 5682263785514463297550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1657386792662171752) (lf 1089588)) (node (node (lf 10604437638) (lf 8855473095452583051340) (lf 10604437638) (lf 10604437638)) (node (lf 1035941177349128326) (lf 81370034929684) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 14020088513050675216444) (lf 126452763656294)) (node (node (lf 52231030431759) (lf 1022413882368851988) (lf 52231030431759) (lf 52231030431759)) (node (lf 52233044189211) (lf 10335518746) (lf 52233044189211) (lf 52233044189211)) (lf 3457327) (lf 8043699237328807100446)) (node (node (lf 97318390292621) (lf 1022425980218163268) (lf 97318390292621) (lf 97318390292621)) (node (lf 131957033566376) (lf 770140) (lf 131957033566376) (lf 131957033566376)) (lf 3539315) (lf 13825065012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135033558256894004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 7010429357724455305228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1859755) (lf 3473791)) (node (node (lf 918828891648401540) (lf 13691191372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570860077) (lf 846754799298019342) (lf 68723570860077) (lf 68723570860077)) (lf 2023651) (lf 14630821978)) (node (node (lf 120409073901723) (lf 1080990361923141718) (lf 120409073901723) (lf 120409073901723)) (node (lf 8043708269824413548682) (lf 792716001010778134) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1148555360443678910) (lf 13825064988)) (node (node (lf 125905692565667) (lf 1022421579353014298) (lf 125905692565667) (lf 125905692565667)) (node (lf 69825364451359) (lf 127550328897568) (lf 69825364451359) (lf 69825364451359)) (lf 3293511) (lf 11543429164))) (node (node (node (lf 172037) (lf 113255469662262) (lf 172037) (lf 172037)) (node (lf 97318524526737) (lf 846753699786391564) (lf 97318524526737) (lf 97318524526737)) (lf 16175177933) (lf 131950321729564)) (node (node (lf 2214731789) (lf 125358956118106) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 107761669537806) (lf 69823216705583) (lf 69823216705583)) (lf 2007269) (lf 1080976069681348684)) (node (node (lf 18143888187405) (lf 1022399588180606988) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893197967) (lf 846759199492243478) (lf 13893197967) (lf 13893197967)) (lf 3162383) (lf 131948912230428)) (node (node (lf 1384489) (lf 124805710282790) (lf 1384489) (lf 1384489)) (node (lf 130307766132933) (lf 846773493143404592) (lf 130307766132933) (lf 130307766132933)) (lf 3539291) (lf 113261375242286))) (node (node (node (lf 204817) (lf 113262180548666) (lf 204817) (lf 204817)) (node (lf 33538930286629) (lf 9395699724) (lf 33538930286629) (lf 33538930286629)) (lf 7449731119) (lf 94566926450732)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 792714901499150356) (lf 1613893) (lf 1613893)) (lf 13872496543863466164280) (lf 8926462038)) (node (node (lf 34636831121431) (lf 1022408384407977998) (lf 34636831121431) (lf 34636831121431)) (node (lf 14698569923) (lf 84668703834138) (lf 14698569923) (lf 14698569923)) (lf 3178785) (lf 10603642910)) (node (node (lf 3959791659) (lf 124807186710584) (lf 3959791659) (lf 3959791659)) (node (lf 1908841) (lf 1044938474623041596) (lf 1908841) (lf 1908841)) (lf 3539307) (lf 8855419035764380090414))) (node (node (node (lf 11476770955) (lf 1080966172667199546) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 5682272792713718054926) (lf 1531963) (lf 1531963)) (lf 1085498367919587504) (lf 125353251864628)) (node (node (lf 3825410071) (lf 1026933971449725006) (lf 3825410071) (lf 3825410071)) (node (lf 4899528773) (lf 103364025614356) (lf 4899528773) (lf 4899528773)) (lf 1139548161054703804) (lf 837756396002066460)) (node (node (lf 105014031999119) (lf 124804502618132) (lf 105014031999119) (lf 105014031999119)) (node (lf 104576584825608357357895706) (lf 846773490995822624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473717) (lf 1080950779504410654)) (node (node (lf 103915728511117) (lf 1044959921408114758) (lf 103915728511117) (lf 103915728511117)) (lf 892971) (lf 3424633) (lf 16107044916)))) (node (node (node (node (lf 1597573) (lf 13690830902) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 666609716973174796) (lf 105015240155279) (lf 105015240155279)) (lf 7584194661) (lf 94566925828124)) (node (node (lf 81605370651179753903570950) (lf 119860592590926) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570810909) (lf 1044913185855111182) (lf 68723570810909) (lf 68723570810909)) (lf 1859763) (lf 1089656)) (node (node (lf 981886983952621706) (lf 138546787582038) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12249124504285601153036) (lf 82469546360854) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3416479) (lf 15435874332)) (node (node (lf 1368103) (lf 1044959918455324698) (lf 1368103) (lf 1368103)) (node (lf 69825364353055) (lf 15570108448) (lf 69825364353055) (lf 69825364353055)) (lf 3440975) (lf 11543707692))) (node (node (node (lf 1220741) (lf 119852807929910) (lf 1220741) (lf 1220741)) (node (lf 132503030833297) (lf 76972122439692) (lf 132503030833297) (lf 132503030833297)) (lf 15906676909) (lf 10604306462)) (node (node (lf 1187983) (lf 138553095848026) (lf 1187983) (lf 1187983)) (node (lf 69823216672799) (lf 1044913185855619086) (lf 69823216672799) (lf 69823216672799)) (lf 8121147479) (lf 1135019265344110668)) (node (node (lf 51129505521677) (lf 792710506875322380) (lf 51129505521677) (lf 51129505521677)) (node (lf 1695949) (lf 104463671476246) (lf 1695949) (lf 1695949)) (lf 3195157) (lf 1035953265466703900)) (node (node (lf 3825541157) (lf 1022425978204897318) (lf 3825541157) (lf 3825541157)) (node (lf 8707908163813707907236) (lf 11811913776) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424613) (lf 126455514972206))) (node (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (node (lf 33538661720085) (lf 855760901188861964) (lf 33538661720085) (lf 33538661720085)) (lf 16175194287) (lf 918829990421299246)) (node (node (lf 10182836931263069331460) (lf 139654889193596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 15369609413) (lf 891794094777696276) (lf 15369609413) (lf 15369609413)) (lf 1007675) (lf 119855693889626)) (node (node (lf 52231030448159) (lf 124804099964942) (lf 52231030448159) (lf 52231030448159)) (node (lf 2007189) (lf 84668569813018) (lf 2007189) (lf 2007189)) (lf 3309861) (lf 113260301500446)) (node (node (lf 12550791339) (lf 15234482232) (lf 12550791339) (lf 12550791339)) (node (lf 66528037642341) (lf 104459913625662) (lf 66528037642341) (lf 66528037642341)) (lf 3441009) (lf 9372080992216517935150))) (node (node (node (lf 13624270987) (lf 8486529196882861523002) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550600218) (lf 7231799294908138962958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 958515) (lf 112159112134710)) (node (node (lf 1269787) (lf 1135020364117229646) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 1044916484390486036) (lf 5302231115) (lf 5302231115)) (lf 2089087) (lf 86867190202396)) (node (node (lf 104464276177038) (lf 1022401787874983958) (lf 104464276177038) (lf 104464276177038)) (node (lf 137453652033690) (lf 104457765847072) (lf 137453652033690) (lf 137453652033690)) (lf 3359035) (lf 8486529181489698734110)) (node (node (lf 6936768500368374268044) (lf 1859676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 811083) (lf 3219847) (lf 981896874993221684)))) (node (node (node (node (lf 1204363) (lf 15301640246) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 675616916093714444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8389501029) (lf 9060122652)) (node (node (lf 6420178585566483398790) (lf 138552290541646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16912982202) (lf 96766553096206) (lf 16912982202) (lf 16912982202)) (lf 8389599349) (lf 17046757502)) (node (node (lf 33537319477275) (lf 8855473103149164445786) (lf 33537319477275) (lf 33537319477275)) (node (lf 15906480269) (lf 792716004097916950) (lf 15906480269) (lf 15906480269)) (lf 3383707) (lf 17046683676)) (node (node (lf 88859811120682653817520134) (lf 1022420480512458788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1892579) (lf 11006623780) (lf 1892579) (lf 1892579)) (lf 3424599) (lf 1135001672419835948))) (node (node (node (lf 188423) (lf 138546787303478) (lf 188423) (lf 188423)) (node (lf 1080961228892078224) (lf 6936714439023520940044) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7584211047) (lf 783720902088310828)) (node (node (lf 1204243) (lf 15301804132) (lf 1204243) (lf 1204243)) (node (lf 140200551768223) (lf 675621310113693716) (lf 140200551768223) (lf 140200551768223)) (lf 8523800631) (lf 1026933973664432206)) (node (node (lf 51131384569877) (lf 1022421578413490188) (lf 51131384569877) (lf 51131384569877)) (node (lf 1679505) (lf 10067083286) (lf 1679505) (lf 1679505)) (lf 3162391) (lf 126451891093532)) (node (node (lf 11342766245) (lf 11140882470) (lf 11342766245) (lf 11342766245)) (node (lf 57731273252903) (lf 104459913379896) (lf 57731273252903) (lf 57731273252903)) (lf 3424615) (lf 139649654702126))) (node (node (node (lf 1384593) (lf 918836584336949306) (lf 1384593) (lf 1384593)) (node (lf 34638441930775) (lf 9395994636) (lf 34638441930775) (lf 34638441930775)) (lf 17114718415) (lf 1080959577006932014)) (node (node (lf 84022336846697872777953286) (lf 981896877006602316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98530627489893313900199942) (lf 9932374036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056379) (lf 125353252028516)) (node (node (lf 52231030431771) (lf 9530466318) (lf 52231030431771) (lf 52231030431771)) (node (lf 12618104422856248672278) (lf 846761398649716762) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375405) (lf 131951999451166)) (node (node (lf 1417261) (lf 124807186989116) (lf 1417261) (lf 1417261)) (node (lf 131957033582820) (lf 127556503011396) (lf 131957033582820) (lf 131957033582820)) (lf 3391859) (lf 102260353220660))) (node (node (node (lf 42334217805837) (lf 1135009369001230394) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029098) (lf 8559964868217642598414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811091) (lf 119855693643830)) (node (node (lf 50031738740763) (lf 9298239990318203011150) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758980291) (lf 693636809745448982) (lf 13758980291) (lf 13758980291)) (lf 14093884496544902398014) (lf 86869471903772)) (node (node (lf 1297054836503805968) (lf 1022425977131155478) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 51133398229021) (lf 103360267517984) (lf 51133398229021) (lf 51133398229021)) (lf 3506491) (lf 9298239963929923944478)) (node (node (lf 8707709974640019669132) (lf 5460875833932270125068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1958125) (lf 3441021) (lf 138546787303476))))) (node (node (node (node (node (lf 155659) (lf 125352379449396) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 6051198665889813790732) (lf 26941189316623) (lf 26941189316623)) (lf 1958091) (lf 3383707)) (node (node (lf 918813498284261508) (lf 125358016593996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33539064504349) (lf 693632414114856974) (lf 33539064504349) (lf 33539064504349)) (lf 2007267) (lf 13691297868)) (node (node (lf 120407194820755) (lf 1080983764853276758) (lf 120407194820755) (lf 120407194820755)) (node (lf 13893197963) (lf 693636812295585814) (lf 13893197963) (lf 13893197963)) (lf 1148555360443678910) (lf 5771804700)) (node (node (lf 55528894341157) (lf 1022408385213284378) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232909938719) (lf 12751192096) (lf 52232909938719) (lf 52232909938719)) (lf 3342661) (lf 1135001672419295276))) (node (node (node (lf 7158066364012550996100) (lf 17046683702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 84671790792716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7315497005) (lf 8926183452)) (node (node (lf 1187857) (lf 983126) (lf 1187857) (lf 1187857)) (node (lf 34638576148511) (lf 846754801579950094) (lf 34638576148511) (lf 34638576148511)) (lf 7852564533) (lf 1026932874152804428)) (node (node (lf 33537051025421) (lf 9298240003512342544486) (lf 33537051025421) (lf 33537051025421)) (node (lf 12322920488879339946054) (lf 82469680775190) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3195149) (lf 1144027563506122780)) (node (node (lf 1035920284480454790) (lf 1044959919126413348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 107598678076773038304280644) (lf 11140841510) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440987) (lf 7600896323561772761134))) (node (node (node (lf 1368199) (lf 138546787582006) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 855760899175546892) (lf 12550824099) (lf 12550824099)) (lf 7449927727) (lf 94566926172204)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 6936669407425293664276) (lf 13356277955) (lf 13356277955)) (lf 1693419988264583272) (lf 125353251864662)) (node (node (lf 34636831121435) (lf 15234859020) (lf 34636831121435) (lf 34636831121435)) (node (lf 1794259) (lf 846761396367786010) (lf 1794259) (lf 1794259)) (lf 3162395) (lf 8855220868584682405918)) (node (node (lf 15637815465) (lf 124806381682736) (lf 15637815465) (lf 15637815465)) (node (lf 9076870068535266394278) (lf 891816086486958140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851) (lf 9298086850338686091310))) (node (node (node (lf 1812062219) (lf 9298086856935755857978) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 666610812324053006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13577312605488510992432) (lf 1105972)) (node (node (lf 86871553228934) (lf 1035940072535146572) (lf 86871553228934) (lf 86871553228934)) (node (lf 126457193447558) (lf 9932570644) (lf 126457193447558) (lf 126457193447558)) (lf 14020088513050138345532) (lf 138547391594616)) (node (node (lf 86441664369572614550798358) (lf 124804502323220) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 52232909905947) (lf 1044919782925385754) (lf 52232909905947) (lf 52232909905947)) (lf 3522863) (lf 9298077834343338311710)) (node (node (lf 95119232770189) (lf 15235317828) (lf 95119232770189) (lf 95119232770189)) (node (lf 909421) (lf 15570108508) (lf 909421) (lf 909421)) (lf 3252619) (lf 704564)))) (node (node (node (node (lf 1138821) (lf 131949449314356) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 7231790286609372577804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1663147) (lf 3506559)) (node (node (lf 1171471) (lf 138552156323916) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 882783596853854222) (lf 68723570860061) (lf 68723570860061)) (lf 2023635) (lf 15301910628)) (node (node (lf 837756402512576650) (lf 1135033558256894038) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1679437) (lf 82467130441750) (lf 1679437) (lf 1679437)) (lf 3195139) (lf 704540)) (node (node (lf 774711505958748292) (lf 1022425977399590938) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69825364418639) (lf 753696) (lf 69825364418639) (lf 69825364418639)) (lf 3342663) (lf 119858310889516))) (node (node (node (lf 303109) (lf 1080977167783411766) (lf 303109) (lf 303109)) (node (lf 132503030849709) (lf 855760899175350284) (lf 132503030849709) (lf 132503030849709)) (lf 16175177901) (lf 8926461980)) (node (node (lf 3288604689) (lf 126458467762266) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705567) (lf 108861181181966) (lf 69823216705567) (lf 69823216705567)) (lf 2023543) (lf 112159112495180)) (node (node (lf 33537319477269) (lf 1022401787203895308) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893165199) (lf 846759199626461206) (lf 13893165199) (lf 13893165199)) (lf 3211535) (lf 139646433148956)) (node (node (lf 2751782949) (lf 1022420480646676518) (lf 2751782949) (lf 2751782949)) (node (lf 130307497435301) (lf 103365904662576) (lf 130307497435301) (lf 130307497435301)) (lf 3318163) (lf 11677646894))) (node (node (node (lf 335889) (lf 12482953274) (lf 335889) (lf 335889)) (node (lf 33538930286613) (lf 846753701934104588) (lf 33538930286613) (lf 33538930286613)) (lf 16175194343) (lf 1135001673023848492)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (node (lf 11953832472922519257092) (lf 81367618813972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1024123) (lf 139646903238742)) (node (node (lf 52229017165847) (lf 1022413881966198798) (lf 52229017165847) (lf 52229017165847)) (node (lf 14698569875) (lf 1044919782924877850) (lf 14698569875) (lf 14698569875)) (lf 3211553) (lf 86867190399006)) (node (node (lf 3959808043) (lf 124807320944696) (lf 3959808043) (lf 3959808043)) (node (lf 62129454243941) (lf 12617220156) (lf 62129454243941) (lf 62129454243941)) (lf 3285391) (lf 9298140893534214635566))) (node (node (node (lf 13624254603) (lf 102262635151418) (lf 13624254603) (lf 13624254603)) (node (lf 34638710399003) (lf 675618011578810382) (lf 34638710399003) (lf 34638710399003)) (lf 974965) (lf 8926462004)) (node (node (lf 2214797333) (lf 1035941170838683726) (lf 2214797333) (lf 2214797333)) (node (lf 7047028807) (lf 855765299235373076) (lf 7047028807) (lf 7047028807)) (lf 139105000128700) (lf 10603446300)) (node (node (lf 87421510402190) (lf 124804502634516) (lf 87421510402190) (lf 87421510402190)) (node (lf 104576584816600607743361050) (lf 96763197653024) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869) (lf 8412697169198452523038)) (node (node (lf 130304812916909) (lf 15235334214) (lf 130304812916909) (lf 130304812916909)) (lf 909411) (lf 3449251) (lf 983092)))) (node (node (node (node (lf 1138823) (lf 13825065014) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 8559955859918876213260) (lf 131403519221903) (lf 131403519221903)) (lf 8389533805) (lf 95666437472284)) (node (node (lf 113810124955787) (lf 126457662455886) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723570745373) (lf 9529720846) (lf 68723570745373) (lf 68723570745373)) (lf 1728691) (lf 16912523388)) (node (node (lf 981886983751221386) (lf 139646433427542) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758980237) (lf 82469680578582) (lf 13758980237) (lf 13758980237)) (lf 3482023) (lf 16107044892)) (node (node (lf 56628540203047) (lf 1859616) (lf 56628540203047) (lf 56628540203047)) (node (lf 827491) (lf 747687701855387684) (lf 827491) (lf 827491)) (lf 3457359) (lf 138550008840236))) (node (node (node (lf 1351813) (lf 126450683002934) (lf 1351813) (lf 1351813)) (node (lf 1080961229026328744) (lf 1044912086343483404) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16980484301) (lf 918821194462494750)) (node (node (lf 11879456909) (lf 139652607492186) (lf 11879456909) (lf 11879456909)) (node (lf 105015911243935) (lf 9530228750) (lf 105015911243935) (lf 105015911243935)) (lf 8121147447) (lf 113258623844430)) (node (node (lf 51131384602653) (lf 1022413881831981068) (lf 51131384602653) (lf 51131384602653)) (node (lf 1974479) (lf 107762206408726) (lf 1974479) (lf 1974479)) (lf 3227925) (lf 1080989262411497500)) (node (node (lf 7046766629) (lf 124805710577702) (lf 7046766629) (lf 7046766629)) (node (lf 9003056068993060733092) (lf 11811930160) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457381) (lf 131953073193006))) (node (node (node (lf 1384583) (lf 12483231802) (lf 1384583) (lf 1384583)) (node (lf 93091568025198314593337380) (lf 891789698207891468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 17114718439) (lf 95666437799982)) (node (node (lf 10000416900) (lf 927853681478058060) (lf 10000416900) (lf 10000416900)) (node (lf 1026932878448541828) (lf 81370034733076) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2072827) (lf 1035953267547095140)) (node (node (lf 17044242358287) (lf 124804099981326) (lf 17044242358287) (lf 17044242358287)) (node (lf 134154513055892) (lf 84668704030746) (lf 134154513055892) (lf 134154513055892)) (lf 3211559) (lf 10603905054)) (node (node (lf 11745452171) (lf 1859640) (lf 11745452171) (lf 11745452171)) (node (lf 66528037642281) (lf 12751454270) (lf 66528037642281) (lf 66528037642281)) (lf 3457393) (lf 138546787041332))) (node (node (node (lf 11476885643) (lf 8855464078357723643962) (lf 11476885643) (lf 11476885643)) (node (lf 94905178115550791936065562) (lf 7305586271203111387150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 974947) (lf 112159246352438)) (node (node (lf 32437673631771) (lf 8855419053356566134862) (lf 32437673631771) (lf 32437673631771)) (node (lf 6107537483) (lf 9932865556) (lf 6107537483) (lf 6107537483)) (lf 69826438225983) (lf 981871586225405980)) (node (node (lf 10625473221738958618640) (lf 1022407285433204758) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 137453651968154) (lf 6174474272) (lf 137453651968154) (lf 137453651968154)) (lf 3391803) (lf 1026907584512950302)) (node (node (lf 8707709976289488486564) (lf 127558583386206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 811051) (lf 3375485) (lf 1080977167783411764)))) (node (node (node (node (lf 1335435) (lf 15435874358) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 693631310576697356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315693645) (lf 1089564)) (node (node (lf 7600770206283894702214) (lf 139651802185806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138551150198956) (lf 846754799298215950) (lf 138551150198956) (lf 138551150198956)) (lf 8121131109) (lf 927853682350473292)) (node (node (lf 51129505521691) (lf 9372026973210245202010) (lf 51129505521691) (lf 51129505521691)) (node (lf 1062962225558880396) (lf 96767089967126) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3211529) (lf 112158239719452)) (node (node (lf 88859811120685952419553286) (lf 1022421580024102948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1859779) (lf 882796790993584166) (lf 1859779) (lf 1859779)) (lf 3473751) (lf 11677384750))) (node (node (node (lf 319495) (lf 139646433148982) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 6936768482219049484300) (lf 1466419) (lf 1466419)) (lf 8523751535) (lf 94566925893676)) (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (node (lf 105015844126878) (lf 675621311724306452) (lf 105015844126878) (lf 105015844126878)) (lf 7986798679) (lf 1080977169192976462)) (node (node (lf 51131384569869) (lf 1022425976460066828) (lf 51131384569869) (lf 51131384569869)) (node (lf 1974417) (lf 1044917583902130198) (lf 1974417) (lf 1974417)) (lf 3227927) (lf 131949449314332)) (node (node (lf 11879653543) (lf 15235072038) (lf 11879653543) (lf 11879653543)) (node (lf 108203214782563847118798918) (lf 12751192120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383) (lf 927837186521940014))) (node (node (node (lf 92368641507460) (lf 927843783591706682) (lf 92368641507460) (lf 92368641507460)) (node (lf 31339772698647) (lf 9396011020) (lf 31339772698647) (lf 31339772698647)) (lf 17114718383) (lf 95666438078510)) (node (node (lf 84023517438318590189256710) (lf 8486529206778466173004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217785703672605851654) (lf 90169885884436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2072701) (lf 1135032459349426276)) (node (node (lf 34636696838159) (lf 1022401787740766228) (lf 34636696838159) (lf 34636696838159)) (node (lf 103367511432038389123694614) (lf 103364428267546) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3391789) (lf 10604183582)) (node (node (lf 26941055082509) (lf 16845865020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080992019110461608) (lf 13288308806) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424627) (lf 981886979388424244))) (node (node (node (lf 80999653353768227677749252) (lf 1144016568390189114) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150619963546) (lf 82472901722126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 811059) (lf 125353251864630)) (node (node (lf 50031738707979) (lf 9372026966613175435342) (lf 50031738707979) (lf 50031738707979)) (node (lf 14698520779) (lf 6936669408524805292054) (lf 14698520779) (lf 14698520779)) (lf 14093884496544365527102) (lf 11543085084)) (node (node (lf 2617548835) (lf 124804636835862) (lf 2617548835) (lf 2617548835)) (node (lf 68725718605853) (lf 103360401735712) (lf 68725718605853) (lf 68725718605853)) (lf 3522875) (lf 9372026940224896368670)) (node (node (lf 8707709976289488437388) (lf 639588115048153100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1941731) (lf 3473789) (lf 119854821228596))))) (node (node (node (node (node (lf 286731) (lf 1080990361923141684) (lf 286731) (lf 286731)) (node (lf 61026184060967) (lf 6493920523659648335884) (lf 61026184060967) (lf 61026184060967)) (lf 1958059) (lf 3408255)) (node (node (lf 7527046280383705464964) (lf 126457528238156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 68723570860085) (lf 84671925010446) (lf 68723570860085) (lf 68723570860085)) (lf 2007251) (lf 13825515598)) (node (node (lf 102815008776331) (lf 119854821228630) (lf 102815008776331) (lf 102815008776331)) (node (lf 14698504387) (lf 8559982887014198624278) (lf 14698504387) (lf 14698504387)) (lf 140204511772862) (lf 12482723868)) (node (node (lf 88255274414891845003001860) (lf 1022413882771505178) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69825364451407) (lf 108857825738784) (lf 69825364451407) (lf 69825364451407)) (lf 3211591) (lf 102266124582956))) (node (node (node (lf 1089541) (lf 927853678659469366) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 792710503452639244) (lf 1450033) (lf 1450033)) (lf 16175177957) (lf 119855693643804)) (node (node (lf 1140973581) (lf 16912449622) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705591) (lf 103363622961166) (lf 69823216705591) (lf 69823216705591)) (lf 16980549861) (lf 1026932874287022156)) (node (node (lf 51129237069837) (lf 1022395190134030348) (lf 51129237069837) (lf 51129237069837)) (node (lf 12322920488879339945998) (lf 1044917583901818902) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3244301) (lf 119852807929884)) (node (node (lf 1035923583082487942) (lf 15235055652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 107598678076773038304280612) (lf 96763331936304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473755) (lf 837765193974366254))) (node (node (node (lf 1630343) (lf 1144052852273938486) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 76971988418572) (lf 12550824083) (lf 12550824083)) (lf 8523735119) (lf 1026915281966759980)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 693635712649740308) (lf 13624713411) (lf 13624713411)) (lf 13872496543863466164280) (lf 126452897726550)) (node (node (lf 52229017165851) (lf 1022399588314824718) (lf 52229017165851) (lf 52229017165851)) (node (lf 1728707) (lf 882790193923620890) (lf 1728707) (lf 1728707)) (lf 3277083) (lf 10603626526)) (node (node (lf 1400875) (lf 1044959919931719728) (lf 1400875) (lf 1400875)) (node (lf 8781695141208057757862) (lf 108864268189756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441003) (lf 981880382318886958))) (node (node (node (lf 9597722763) (lf 9371873833230728282170) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 666610813934665742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1657386792662171696) (lf 112159112134708)) (node (node (lf 1677910037) (lf 9372026965513663807564) (lf 1677910037) (lf 1677910037)) (node (lf 126457663250566) (lf 846758099980615700) (lf 126457663250566) (lf 126457663250566)) (lf 114852565098911132447113276) (lf 139646903238776)) (node (node (lf 105014032031895) (lf 1022420479438716948) (lf 105014032031895) (lf 105014032031895)) (node (lf 104576584825608357357961290) (lf 10335535130) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391797) (lf 8855364983772758523934)) (node (node (lf 103915728511141) (lf 124807858061382) (lf 103915728511141) (lf 103915728511141)) (node (lf 893027) (lf 15570108510) (lf 893027) (lf 893027)) (lf 3375481) (lf 14630469684)))) (node (node (node (node (lf 1204357) (lf 12482723894) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 7305577262904345001996) (lf 97318524510351) (lf 97318524510351)) (lf 9224444023323630321834) (lf 3539327)) (node (node (lf 43433863667727) (lf 139651667968076) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661785629) (lf 78071499849742) (lf 33538661785629) (lf 33538661785629)) (lf 2023603) (lf 15436128358)) (node (node (lf 981871590588432522) (lf 1135039055815114838) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 42336231399437) (lf 846759197344530454) (lf 42336231399437) (lf 42336231399437)) (lf 3260675) (lf 14630469660)) (node (node (lf 8412490009117514285188) (lf 124804905271322) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232641437727) (lf 127550328913952) (lf 52232641437727) (lf 52232641437727)) (lf 3375437) (lf 125355869110316))) (node (node (node (lf 565253) (lf 113257751363638) (lf 565253) (lf 565253)) (node (lf 132503030849705) (lf 891789696731185164) (lf 132503030849705) (lf 132503030849705)) (lf 16980484325) (lf 138547391594524)) (node (node (lf 9731956877) (lf 131956025983066) (lf 9731956877) (lf 9731956877)) (node (lf 34638307647519) (lf 78071634558990) (lf 34638307647519) (lf 34638307647519)) (lf 8523817079) (lf 112159246712908)) (node (node (lf 51129505521685) (lf 1022407284762116108) (lf 51129505521685) (lf 51129505521685)) (node (lf 16040714383) (lf 103364159832086) (lf 16040714383) (lf 16040714383)) (lf 3260687) (lf 119854821228572)) (node (node (lf 3288670247) (lf 1022421580158320678) (lf 3288670247) (lf 3288670247)) (node (lf 9003074085041039229124) (lf 104465416306736) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3514795) (lf 119858445107246))) (node (node (node (lf 598033) (lf 119859250413626) (lf 598033) (lf 598033)) (node (lf 64325524332597) (lf 8560136003903971360780) (lf 64325524332597) (lf 64325524332597)) (lf 17114734831) (lf 95666437521454)) (node (node (lf 83417800140907063963435012) (lf 16912449656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681079912863791333380) (lf 846758097832902676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1040507) (lf 1026940570734198874)) (node (node (lf 34636831121423) (lf 124804099670030) (lf 34636831121423) (lf 34636831121423)) (node (lf 2007237) (lf 10335027226) (lf 2007237) (lf 2007237)) (lf 3244321) (lf 8855274911780210950174)) (node (node (lf 11745468587) (lf 124807857881144) (lf 11745468587) (lf 11745468587)) (node (lf 66527500755045) (lf 12617236540) (lf 66527500755045) (lf 66527500755045)) (lf 3375473) (lf 9298239972726016966702))) (node (node (node (lf 10403045515) (lf 1144016568389910586) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124558541550665770) (lf 6493929531958414721038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 958563) (lf 138547391594548)) (node (node (lf 3825410069) (lf 1080977167783477326) (lf 3825410069) (lf 3825410069)) (node (lf 7047028805) (lf 891794096254402580) (lf 7047028805) (lf 7047028805)) (lf 139105000063164) (lf 918821190502694940)) (node (node (lf 104464276209814) (lf 1044959918052671508) (lf 104464276209814) (lf 104464276209814)) (node (lf 104576584825607806998102042) (lf 96763331870752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424567) (lf 8855419026968287068190)) (node (node (lf 130304007577741) (lf 15234482268) (lf 130304007577741) (lf 130304007577741)) (lf 909387) (lf 3473785) (lf 16912449588)))) (node (node (node (node (lf 1204359) (lf 704566) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 81373255860236) (lf 105015105904783) (lf 105015105904783)) (lf 7584194637) (lf 95666571690012)) (node (node (lf 113811198697611) (lf 131955220676686) (lf 113811198697611) (lf 113811198697611)) (node (lf 139100906021037) (lf 91268994875406) (lf 139100906021037) (lf 139100906021037)) (lf 9224480056518695862450) (lf 16912539772)) (node (node (lf 18143888236565) (lf 1144052852273938518) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713566560397) (lf 1044917583901622294) (lf 112713566560397) (lf 112713566560397)) (lf 3514795) (lf 983068)) (node (node (lf 88858040197222780681601030) (lf 1022408385884373028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 843875) (lf 96768029491236) (lf 843875) (lf 843875)) (lf 3490127) (lf 139649520484396))) (node (node (node (lf 1613957) (lf 131948912230454) (lf 1613957) (lf 1613957)) (node (lf 1080961229026328720) (lf 9395503116) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16980484269) (lf 927828393717252126)) (node (node (lf 1187981) (lf 126459138850916) (lf 1187981) (lf 1187981)) (node (lf 140200551866543) (lf 127552879132686) (lf 140200551866543) (lf 140200551866543)) (lf 8523800679) (lf 113258758062158)) (node (node (lf 33537050976269) (lf 124803965452300) (lf 33537050976269) (lf 33537050976269)) (node (lf 1695889) (lf 891795195900248086) (lf 1695889) (lf 1695889)) (lf 3277077) (lf 125352379449372)) (node (node (lf 7046832169) (lf 124805710594086) (lf 7046832169) (lf 7046832169)) (node (lf 9003074083391570215076) (lf 127555160834096) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079) (lf 11677925422))) (node (node (node (lf 1187973) (lf 138550948364346) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337364) (lf 76972122931212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16040911055) (lf 981880385204600878)) (node (node (lf 1237015) (lf 981896874993303628) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 81370168950804) (lf 1630279) (lf 1630279)) (lf 2089211) (lf 1035953267681312868)) (node (node (lf 52228882915351) (lf 1044959917650018318) (lf 52228882915351) (lf 52228882915351)) (node (lf 52232641372183) (lf 10335223834) (lf 52232641372183) (lf 52232641372183)) (lf 3260711) (lf 119857371365406)) (node (node (lf 12550758563) (lf 1022425979681292348) (lf 12550758563) (lf 12550758563)) (node (lf 108807751456828358694338600) (lf 108864805060676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3482023) (lf 12482723892))) (node (node (node (lf 13624369291) (lf 9298239979323086733370) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124557991190806554) (lf 675618015605342222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 974931) (lf 113258623778870)) (node (node (lf 50029859676187) (lf 9298140911126400680014) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107553867) (lf 9932881940) (lf 6107553867) (lf 6107553867)) (lf 14093884496544902529118) (lf 1026907583170199580)) (node (node (lf 1297054836638056472) (lf 1022408384944848918) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1126020317460381850) (lf 6308692000) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955) (lf 8855473070163815612446)) (node (node (lf 8707655931444491223180) (lf 1859678) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 614443) (lf 3391869) (lf 113257751363636)))) (node (node (node (node (lf 1597579) (lf 16107044918) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 693631312187310092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7315693613) (lf 1105948)) (node (node (lf 7600842263877932630150) (lf 14630469718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16912982188) (lf 78071500046350) (lf 16912982188) (lf 16912982188)) (lf 8121131061) (lf 927853682484691020)) (node (node (lf 15944730714125) (lf 1144034160576233562) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 846759197344727062) (lf 1695823) (lf 1695823)) (lf 3227913) (lf 113255469662236)) (node (node (lf 127005338427555) (lf 1022425978070679588) (lf 127005338427555) (lf 127005338427555)) (node (lf 1859747) (lf 1044926379994841126) (lf 1859747) (lf 1859747)) (lf 3490135) (lf 1035923578652377134))) (node (node (node (lf 581639) (lf 1144034160575987766) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 792710506405560332) (lf 3691421747) (lf 3691421747)) (lf 7584211023) (lf 94566925910060)) (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (node (lf 139650796044446) (lf 675621314140225556) (lf 139650796044446) (lf 139650796044446)) (lf 7986798647) (lf 113258624122958)) (node (node (lf 1302559) (lf 124803965747212) (lf 1302559) (lf 1302559)) (node (lf 131955221430416) (lf 10067099670) (lf 131955221430416) (lf 131955221430416)) (lf 3277079) (lf 94568603549726)) (node (node (lf 15637749927) (lf 11141079078) (lf 15637749927) (lf 15637749927)) (node (lf 108203214782563847118798886) (lf 13288128568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506535) (lf 8486430111093989425198))) (node (node (node (lf 1138699) (lf 8043708259921224646714) (lf 1138699) (lf 1138699)) (node (lf 34638307680279) (lf 127552744914956) (lf 34638307680279) (lf 34638307680279)) (lf 16040714415) (lf 1144009971790233646)) (node (node (lf 86871553228934) (lf 8855464088253328293964) (lf 86871553228934) (lf 86871553228934)) (node (lf 98531217821732469624815622) (lf 792714904452071444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 14020088513050675347548) (lf 1144039658604183652)) (node (node (lf 52228882882575) (lf 1022407285298987028) (lf 52228882882575) (lf 52228882882575)) (node (lf 1794139) (lf 104463939911706) (lf 1794139) (lf 1794139)) (lf 3457325) (lf 138549069316126)) (node (node (lf 90673421238059478307651596) (lf 124807321190462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128108541542568) (lf 13288325190) (lf 128108541542568) (lf 128108541542568)) (lf 3473779) (lf 1080966172666970164))) (node (node (node (lf 81000833945388945089052676) (lf 113263388508236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224218816401005428890) (lf 693632410088325134) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 679987) (lf 138547391594550)) (node (node (lf 85231410240267290920763402) (lf 1135020364117508174) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758980235) (lf 7231817313704694988822) (lf 13758980235) (lf 13758980235)) (lf 115457101795695841518534718) (lf 11677319196)) (node (node (lf 11208532131) (lf 124804636852246) (lf 11208532131) (lf 11208532131)) (node (lf 68725718491165) (lf 1044938474622779424) (lf 68725718491165) (lf 68725718491165)) (lf 3350935) (lf 783720898934194220)) (node (node (lf 1433647) (lf 639588119074684940) (lf 1433647) (lf 1433647)) (lf 1941707) (lf 3506557) (lf 1135026961187029044))))) (node (node (node (node (node (lf 548875) (lf 126451891093556) (lf 548875) (lf 548875)) (node (lf 61026184060943) (lf 666609714423037964) (lf 61026184060943) (lf 61026184060943)) (lf 1859787) (lf 3441023)) (node (node (lf 918828891447050372) (lf 131955086458956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33539064438813) (lf 792711602964267022) (lf 33539064438813) (lf 33539064438813)) (lf 2007219) (lf 1089622)) (node (node (lf 120407194820747) (lf 1135026961187029078) (lf 120407194820747) (lf 120407194820747)) (node (lf 14698504331) (lf 84672461881366) (lf 14698504331) (lf 14698504331)) (lf 140204511707326) (lf 13690830876)) (node (node (lf 95119098552483) (lf 1022420479841370138) (lf 95119098552483) (lf 95119098552483)) (node (lf 52232909873183) (lf 6308986912) (lf 52232909873183) (lf 52232909873183)) (lf 3260743) (lf 112161729380396))) (node (node (node (lf 106501) (lf 112155958018102) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 76969572302860) (lf 62125695688749) (lf 62125695688749)) (lf 16980517101) (lf 125353251864604)) (node (node (lf 2214731791) (lf 17046683734) (lf 2214731791) (lf 2214731791)) (node (lf 34638576082975) (lf 104463134605326) (lf 34638576082975) (lf 34638576082975)) (lf 2072821) (lf 1035940073541779532)) (node (node (lf 51131384569883) (lf 1022398488668962828) (lf 51131384569883) (lf 51131384569883)) (node (lf 100949364644899552838074382) (lf 10066788374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3260685) (lf 126450683002908)) (node (node (lf 1035923583015338118) (lf 1022413883576811558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 107598678076771388835266596) (lf 11811618864) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490139) (lf 112161863598126))) (node (node (node (lf 139271) (lf 112162668904506) (lf 139271) (lf 139271)) (node (lf 31339638579237) (lf 76972122636300) (lf 31339638579237) (lf 31339638579237)) (lf 8523735087) (lf 1080958477495304236)) (node (node (lf 14161240211) (lf 16107110512) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 84672327663636) (lf 13624729795) (lf 13624729795)) (lf 1693419988264583224) (lf 131950321729622)) (node (node (lf 18144022421519) (lf 1022407284896333838) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728659) (lf 84668569616410) (lf 1728659) (lf 1728659)) (lf 3522847) (lf 1026907583170379806)) (node (node (lf 3154485291) (lf 16845766704) (lf 3154485291) (lf 3154485291)) (node (lf 9076870067985174806694) (lf 103360401997884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387) (lf 1080959575597432878))) (node (node (node (lf 10403029131) (lf 981886979388653626) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136309) (lf 666610816350584846) (lf 66524279136309) (lf 66524279136309)) (lf 16175145137) (lf 8926183476)) (node (node (lf 2214797335) (lf 981897974504931406) (lf 2214797335) (lf 2214797335)) (node (lf 1035941177349128326) (lf 8560136008302017871892) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139105000128748) (lf 86864908501020)) (node (node (lf 105014032031887) (lf 1022425976996937748) (lf 105014032031887) (lf 105014032031887)) (node (lf 104576584825608357357961242) (lf 127553684439066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424565) (lf 1026907583170658334)) (node (node (lf 97318390243469) (lf 124807858077766) (lf 97318390243469) (lf 97318390243469)) (lf 893003) (lf 3408249) (lf 15301640244)))) (node (node (node (node (lf 1335429) (lf 102260353220662) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 666609716838957068) (lf 97318524477583) (lf 97318524477583)) (lf 1941613) (lf 86870344319004)) (node (node (lf 81604190059559036492267526) (lf 13825130574) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 68723570810925) (lf 78071634067470) (lf 68723570810925) (lf 68723570810925)) (lf 1859795) (lf 16107217008)) (node (node (lf 981886983952621714) (lf 1144046255204073558) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 51132458639373) (lf 882787994900365334) (lf 51132458639373) (lf 51132458639373)) (lf 3326211) (lf 15301640220)) (node (node (lf 1026913085091496068) (lf 124804905287706) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69825364418591) (lf 770080) (lf 69825364418591) (lf 69825364418591)) (lf 3457357) (lf 131952938975276))) (node (node (node (lf 1155205) (lf 1135020364117164086) (lf 1155205) (lf 1155205)) (node (lf 132503030849681) (lf 76971988221964) (lf 132503030849681) (lf 132503030849681)) (lf 15906676941) (lf 10604290078)) (node (node (lf 11879456911) (lf 14630715482) (lf 11879456911) (lf 11879456911)) (node (lf 69823216672815) (lf 9530212366) (lf 69823216672815) (lf 69823216672815)) (lf 8121147495) (lf 1135019265209892940)) (node (node (lf 33537319477261) (lf 1022408384273760268) (lf 33537319477261) (lf 33537319477261)) (node (lf 1071970524325265550) (lf 855766398747000854) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3178773) (lf 1144034160575987740)) (node (node (lf 7046766631) (lf 1022424878693253158) (lf 7046766631) (lf 7046766631)) (node (lf 9003074085041039229092) (lf 1044931877553274928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845) (lf 125356003328046))) (node (node (node (lf 79791760605869320014184452) (lf 126456320278586) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 103363488743436) (lf 31339638464533) (lf 31339638464533)) (lf 16175194319) (lf 11678031918)) (node (node (lf 10182728842672787832836) (lf 17046683768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15369543875) (lf 855765297221861396) (lf 15369543875) (lf 15369543875)) (lf 1007707) (lf 1080983766262743130)) (node (node (lf 52229017165839) (lf 1022425976594284558) (lf 52229017165839) (lf 52229017165839)) (node (lf 1613973) (lf 96767358402586) (lf 1613973) (lf 1613973)) (lf 3260709) (lf 112160789856286)) (node (node (lf 12550774955) (lf 6644531256) (lf 12550774955) (lf 12550774955)) (node (lf 66528037642343) (lf 127555966140476) (lf 66528037642343) (lf 66528037642343)) (lf 3408241) (lf 1135002771931463726))) (node (node (node (lf 11476787339) (lf 9371927876426256826426) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 6936651389728249266190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 958547) (lf 1089590)) (node (node (lf 3825475609) (lf 113257751429198) (lf 3825475609) (lf 3825475609)) (node (lf 1663051) (lf 81370169442324) (lf 1663051) (lf 1663051)) (lf 1139548161054703804) (lf 927828389891653660)) (node (node (lf 104464276209806) (lf 15234924564) (lf 104464276209806) (lf 104464276209806)) (node (lf 137453652033738) (lf 11811553312) (lf 137453652033738) (lf 137453652033738)) (lf 3473719) (lf 9298140884738121613342)) (node (node (lf 130304812884109) (lf 127558583386204) (lf 130304812884109) (lf 130304812884109)) (lf 909355) (lf 3187075) (lf 17046683700)))) (node (node (node (node (lf 1335431) (lf 14630469686) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 675616912067182604) (lf 105015105872015) (lf 105015105872015)) (lf 7584194605) (lf 8925904924)) (node (node (lf 113811198828687) (lf 13825409102) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685099180) (lf 792711606051405838) (lf 12685099180) (lf 12685099180)) (lf 2007157) (lf 17046741118)) (node (node (lf 18143888236557) (lf 8486529214475047567450) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931085) (lf 10066591766) (lf 13758931085) (lf 13758931085)) (lf 3547567) (lf 16912449564)) (node (node (lf 88859811084653856798556166) (lf 124805576065060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1876195) (lf 11006312484) (lf 1876195) (lf 1876195)) (lf 3359063) (lf 927836087010312236))) (node (node (node (lf 122887) (lf 8053768246) (lf 122887) (lf 122887)) (node (lf 1080961229026295952) (lf 738667308461096972) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15906480301) (lf 86870478995486)) (node (node (lf 1450129) (lf 131956697071716) (lf 1450129) (lf 1450129)) (node (lf 140200551866527) (lf 5682272796012252938260) (lf 140200551866527) (lf 140200551866527)) (lf 8523800663) (lf 981897977390645326)) (node (node (lf 51129237020685) (lf 1022420478901846028) (lf 51129237020685) (lf 51129237020685)) (node (lf 1974477) (lf 82469681070102) (lf 1974477) (lf 1974477)) (lf 3326229) (lf 1080990361923141660)) (node (node (lf 7046897705) (lf 1044959919260631078) (lf 7046897705) (lf 7046897705)) (node (lf 1892455) (lf 12616958008) (lf 1892455) (lf 1892455)) (lf 3408231) (lf 138550143057966))) (node (node (node (lf 1384581) (lf 139650460008506) (lf 1384581) (lf 1384581)) (node (lf 93091568025196665124454420) (lf 1044912086343974924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16040911023) (lf 1026916381478387758)) (node (node (lf 47832447049751) (lf 112158239801420) (lf 47832447049751) (lf 47832447049751)) (node (lf 56630687948871) (lf 1044916484389994516) (lf 56630687948871) (lf 56630687948871)) (lf 2056411) (lf 1080989263820882020)) (node (node (lf 52228882915343) (lf 9530269710) (lf 52228882915343) (lf 52228882915343)) (node (lf 12618104422856248672326) (lf 846761398515499034) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863) (lf 126454441230366)) (node (node (lf 12550758539) (lf 124807186972732) (lf 12550758539) (lf 12550758539)) (node (lf 132506789404901) (lf 13154107460) (lf 132506789404901) (lf 132506789404901)) (lf 3359091) (lf 918836583665713204))) (node (node (node (lf 7453250302387237781643) (lf 9372026955618059157562) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105016045559963) (lf 675618015739559950) (lf 105016045559963) (lf 105016045559963)) (lf 974899) (lf 8926183478)) (node (node (lf 50031738724379) (lf 8486529207877977800782) (lf 50031738724379) (lf 50031738724379)) (node (lf 13893214411) (lf 693636808134836246) (lf 13893214411) (lf 13893214411)) (lf 14093884496544902529086) (lf 1035914782559158300)) (node (node (lf 1297054836638056464) (lf 1022413882503069718) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 68725718605901) (lf 458784) (lf 68725718605901) (lf 68725718605901)) (lf 3473723) (lf 1035914783767707678)) (node (node (lf 8707709976289488486540) (lf 15571116136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 109412288176133264657432618) (lf 3416479) (lf 1135020364117164084)))) (node (node (node (node (lf 1335443) (lf 983094) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 6936669403027247153164) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8389501005) (lf 112159112134684)) (node (node (lf 7600842271574581174406) (lf 15435874390) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1564735) (lf 9529917454) (lf 1564735) (lf 1564735)) (lf 8389566565) (lf 112159112216652)) (node (node (lf 33537051025429) (lf 9372081016405773746266) (lf 33537051025429) (lf 33537051025429)) (node (lf 43435743043599) (lf 855766396733685782) (lf 43435743043599) (lf 43435743043599)) (lf 3260681) (lf 981897974504865820)) (node (node (lf 783718705347707014) (lf 124805576359972) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1876069) (lf 11140530214) (lf 1876069) (lf 1876069)) (lf 3359067) (lf 1135002771930923054))) (node (node (node (lf 1171591) (lf 1035953265466703926) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 792710506539778060) (lf 3959857203) (lf 3959857203)) (lf 7584210991) (lf 11543814188)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (node (lf 1144019321196232862) (lf 693635708623208468) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7986667575) (lf 1144027563976278094)) (node (node (lf 18144022454295) (lf 124803965763596) (lf 18144022454295) (lf 18144022454295)) (node (lf 1728595) (lf 127553416003606) (lf 1728595) (lf 1728595)) (lf 3293463) (lf 774706003098042398)) (node (node (lf 11879653541) (lf 1022425978875985968) (lf 11879653541) (lf 11879653541)) (node (lf 108203214782563297027211302) (lf 770104) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309929) (lf 8855364992568851546158))) (node (node (node (lf 1006739467) (lf 8855364999165921312826) (lf 1006739467) (lf 1006739467)) (node (lf 34638307581975) (lf 5534689832924518449166) (lf 34638307581975) (lf 34638307581975)) (lf 1974385) (lf 8925921332)) (node (node (lf 10134634630) (lf 1026932873280389196) (lf 10134634630) (lf 10134634630)) (node (lf 113263053914246) (lf 96766955749396) (lf 113263053914246) (lf 113263053914246)) (lf 14020088513050675347516) (lf 1144039658738401380)) (node (node (lf 52231030431767) (lf 1022408384810631188) (lf 52231030431767) (lf 52231030431767)) (node (lf 52233044189267) (lf 891797394923503642) (lf 52233044189267) (lf 52233044189267)) (lf 3408175) (lf 139648580960286)) (node (node (lf 90673421238057828838834188) (lf 124807321206846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131957033582760) (lf 127556637229126) (lf 131957033582760) (lf 131957033582760)) (lf 3506547) (lf 13690830900))) (node (node (node (lf 81000834017453136398098436) (lf 13690912844) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9224227823600260169882) (lf 693632411698937870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 111830139851395718072385586) (lf 12483338298)) (node (node (lf 85232590831888008332066826) (lf 9372081009808703979598) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13893198019) (lf 7305604289999667413014) (lf 13893198019) (lf 13893198019)) (lf 140204310388927) (lf 426012)) (node (node (lf 8338730055520019054755) (lf 1044959918186889238) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 52232909938767) (lf 12616957984) (lf 52232909938767) (lf 52232909938767)) (lf 3547567) (lf 11543150636)) (node (node (lf 26941189349415) (lf 5682263784414951669772) (lf 26941189349415) (lf 26941189349415)) (lf 1941675) (lf 3539325) (lf 1035953265466703924))))))
set_option maxRecDepth 524288 in
private def p16916 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27a04cc03f0131026e01f809a810b00bc0424089805e022206ec04101b90ebe1cb83ae87670e5c1d943c587320f121e1c39907850f061cc83c0831700cc0c5418f8066063a169c03505a509e626c827884f7136413d427d89b209f25f8c4cb17e10ec61cb83b0876b0e5c1da44e989a613a2273c4d309cd2c3e01f8b0e802f00cc00b4c8d8856325262ec04318b92e0604c806f00e210325a2c8c90f6e089c3c94b0f81620ca4038809a95df00fc021821c95d700741818c8c94a32944575812917012b3e08a81291441295646182d71149284652a812d0262284252acaef0252295200bc053002e063a515ca2b159e04dc5c04a8b95162c3c0a98b4499472d1c5888153151932860098015021914662658518993f0e5422184bd03260ef227bc4cb09ed327624f841909bf132c26f4c9b839e07d22b8c571158515762ea855c81fb147c07e44e1899613825f9c1cb17e5326619b868298630d041c0836689ef137c61884f68b2717542c94c97870213d22b8c571145204745a14571822a04a450f45198a3215c22d9c4d103960a84136456984a616cc2ea8568992b00bc019822b039a07d22edc5eb067e176a605cc0b08fd2e6e0d589b694270834108827e941700c4017803514260e845054b93806600d45c98b9d07422e6a649c44b078517be2ea85b2857f135426c8211057d14762f1851d009d16c62d885eb0bf114e62f78538990316ec2d245d98bee176423f478599021e14142877e99030a2414787d48a7705cc640853a8a6317c42984c918a9a05e2647c35506421ad2613c0bb01b5148e6138522991b0b8c1974c8b8676016a3e9c23f04821f4a2b6c5eb0ad932262518c878bd6176e2ed847e990b094c2b2c5f70ac914a62a485ef0a5132062f1854c91eb23d4640890691eb0e041c588f491d323a442a45778b7615da641c5f10a4523a615288208dbf0e041c288e8846308c402d46dd807e088a2d3c6dd0dbe016a088c4b707020d041b385a70b5a15e4305827107de13f2087c1110032043a640c38511e131fe1158451043d15ee138857b06d9318626a845b18c115ee2bd857f0b51140e26a84c108a6140a63ec4d1054a0d1a132c4bf04c930de26b8c3698f7134c61b45998bd6166263cc34306dd16562d6859498ef2f5c1d08b9898eb02dc02d4c1389a203dc1bc8c12987715fc2bd45bb8baa16ea300c4d1054a30ea27bc6010ae211de26684f708ee09b2639cc070be53146112821a987b0e5461e4be7815e026a132c0d704c9150e16b83ba88eb0d1423a41d789b2075c13e8be704860914628451f8bde150a173c51f009d075e26c840b03aa075c1734c7183820f7a1acc34106b131be26c82b50a0d31b621d84f48b8f171c1fb4c6b889a14022fac4d906e2124c13f45118a2217d228cc5190be6137a634c1d10819319e26c81d1056a116c13c848d0a11167e301859e88eb133c1b4836707da11d22d0c44d0a0d0d1e25c84f8868b132c30086050a3214442f985a106d20d9c1f3846f09b9038e06280e2846b0d141a38022846708d402c823298cb111c26684b9055e13da1dfc395077d318e17b8c4298c30ad42814c5f837a06e41d74c5d87320e740d045c18a3217041fb4c5b89ca31661fb85f30c06170228ac5150b4d315e1bd8385099a315426e85f30a32167c3008bfe98ab0e1417a8445099a11ac23784f518060d92629c5f70b413146183830500450be617e82f90045300e60185a0989f0a5421a81f2989b16e4303447588ea13d2625c39b073a008a624c4b7071613d22c7c5d50b1d13b621984ec988f105c178831180f20c42622cbe90b99310e21b8c24988310ec61fc4cd09ed15ce1cb84a5085a0eba2b1c09703a20acc10f45139862180218fc3950ae615dc28885130abe16dc2e3820b077e0c7c1fb45178a2e158a2dcc5eb0b7108260e38227041130f616b83be9803300427e4c3b848209b261cc1cb048209d227ac4cd09e930de25384e6986b0d94188859f0c061632619c59f1863180c2f945618baa1582617c19f08ae068a28fc5cb0a3d30b616182e0985700cc0dc817d031d020601781e9010130a62988c278be2152a612c4d9039e103215ec2bb08b60af2611c0c301a5308660e8083086e07ca60fc2770215307601780808b870fdc1de85c30bee16da60dc1b9008605f40d14c19808606ec0d24c17899630541b4826f0b3e11c428c85f309c9305626585710af2146428a85f30b4e0d9c1b4846f07ce1392609c27308fa0daa608c4d3085a12942744c0f899a12e415884fc981b303427285f30a3215c42eb826d07e611fa606c3e507d211fc1368c0b8bb617ac2ba4c0986862fee26b8bfa8207040c0838022980f180c2b84c05899a090425c827517f213da601c5110c0930065fc8270874f0e4c251841d074d0eb61cb83ac97ff133422282f509ea11d41b24bfd81f209d20b1c0d702c52fee180836e97eb0e5c16883b497e31284210828f09bd13ee2668bf50a3217cc5f885730a22181427c84fb08d60f8c26f4bf184de11c45f84bf98c0a2fde2fb857297eb13342b8860104de11dc27c4bf3847e09b21d3c183074d2fc613883e909bd2fbe266859f0b42146428885f30c0a13741f184f497db126420f84de97d709041394be98c061802277c4a709dd2f9e1ba849304f90b9e1ba83490696008a163c2c705cd) (q (ReplayFast.packedGroup 6 0x303213cc24303aa09e26a9c3b503820eb26a8c43703f10e8e24d83a29a9f12e461f4d4d8a2a182c6244d4b996e13d22a1c3950a853526619836a9a8f13746198bfc9a8b13746a1c5bd098517062e08460995b10f41ca83cf195935062de84c69a7f165c2f94c978bf616fc2304c91896e325a28ec51d192134f621881f69a770f442614d3984920e9269bcc3b0c1a30fa5fac4a917e934d62618cab077534ce61f83ef04d9174626285c18b0617422acc5c10ab134c66818c3e9a5f08f42904d2d85ae31241c586091a57164c1914d29879230d2622c43b095a0f446228c3e82c70ac40b145cf868604241b845ad8b5a173a683cd070c0d349e1e883a51a4a13121d1c3d1074534962d685e69a472fa461f4d2189420a1426f4c45988a118268fc065015a30740418d11013214de17b845d0af90b2e17482c1019e14dc16541978772065a68ec431075d346e094807e9a3304a40674d17817a045406745418b161502671c45b0572141a2bec43719c514de2be85369a2b0bac28e45c58b7617120dcc1b9033d344e03380828a57320c29541e3886210340f183ae9a230194056809a88ef2fa460384769a1f11cc23d8d0d987e342e5fc826c9a1306fc0c74d078b061312661c381198534161f18c3e80c7018c04842bf815e084415f86029a07160c3034d0183ce063237dc2910df533f60e78cfd19e133fe0e7827a99fb121c13e4cfb80ce043267cc0ad011133de22384fc99eb0ffc13e4cf389321382293c5270a6933c621a829509d133be20f84e284c708f41314ced880a09fa675c18309460e921a3c2b1068d33a61fa827499cf0a142eb4ce5839a087a671c1cd0819338617a8449064d145e04682f10416145c1fb4ccf8a0a141c2468cce822303dc0884caf894232ba66fc2a310ed337607a8cdb868a13e2575c44915d5336614884a109c1335e29085f299ab09041374cd3982a09ba668c3c9075d333e2028278999b0d0c65e4ccb81e609ba664c277021d331e0e48270998b073c13c4cc3895a126465c4cc18c0a144426e4cbf8832127c26e406f80de028265ec2fb06dd30de63c83fd186d32ee26084530a0132e65f7836507ce0fb426e851309e932de28984de8783115c1e04cb589be31cc1374cb388a613041e383c1037a0f82658cc5306c932be14884e4809f0b2c2be804e995b150c2618cab8b2e17922e4c5150b912ffe03680988b7b14442f3459d85e22ffa2cac2f5068216dc2de8c530b2a16741b6832702a60d6a1abc3570b3316642d14ca983a209e2653c06d0141329625483ac992b01b404d4c9387fa139a62dc45b0a0d30e620f84dc986b10bc25482d1075930c62168c7a984f1264602c41f06ee301461984dc984331cc1384c1f8b261692609c43309d1303621984e6980b0d041bb82f306c92ffe26581cb0516316a0a4ca93029229ea1edc1c307b52ff617a836497e7070c1ef4beb88b214022c8c5910b320d5a5c0c0af013d2bae0e385c685870b0c171431f88920c7a2bdc4d10af52b3e2678c349427132c6064603807e2e022fbc01315d517c61798c128223134408845eb805e30822a1c4bb0a8517a61c28bfe8bc713445fe45e1854a30122efc12d159d177626c8a128baf13445f945d58072309a2e9c4cd1861082621f82088b970a8461c4347899a0d1a2dac067183d09c6268827087470e4c1d140cd805203321ddc395077506160158184859b00b416642cb805a0b2a03dc02700f501f6013807c80ff009c03f40db8072036a06cc03901b1023e01b808e812300dc04841978076065a0ccc03b0331065601d819481a300a4068419b8076066a067c029019d16be2688bea85b700f416d42dd807a0b7216cc03d05b113e626684f8877b0e541de455b8bee156a2d6c5f70b5d148630185208b2f180c2da45878c06165a286c5cb0a1915562e585548a9f172c2a745278b96149a296c5cb0a5915fe2e585868a67178c299456b8afe15aa2a3c57f0a8d16762d6859c8b8f17542e345bf8baa174a2c1c5eb0bd1159e2f585668afb15f42c1458b8afa162a2d5c5ab0b7d155e2d585568aa316ac2a8450b8be2142a23fc5e108fd17262ef847e8b8b177423f45218bae11fa1fbc5c907ed146e2e283f6809f1484027450f8a36013a004c50f0011143628680088a17142c0044c018552111c26680f703963002136c4d104d909d6268827484df1344137427389a209ca26ec4cb09b9139626584e489c7132c2714bed89962fb227ec4cd09f90da6267836886db133c1b64365899e0d921b3c4cf06cd0dae267836a874b0e4c1d24be7807e2f9a63fc399192531be0e68c7e8b4313542d04c6b89aa31aa617c45b18dd13be0218c2e810302cc04044d389a613ba62fc39718bd30b60228c2c989f073c627456388ba158a071c04101c513b626984ec989311146244c238062308a0cfc043033d068602181a08347010c0d141a78086069a171c04505c50b8602282e085bf011416f42e5808a0b92163c045058d141626a85048a0f1354283450189aa1402284c4d50a11069602181a4831b00cc0c6437389ae0dca1b8c4d706e109fe26c827e86df135c1b7437589ae0dd263cc4d718f113ae26984ea810f00bc0434083805e020a0bfc39d02fd034e01880d2813b00fc04e40a1807e02821e3c399078d037e02080de81c30104070409f807e) (ReplayFast.packedGroup 6 0x36dc2cd4dfb987233062898c488b3310ec66045178326145a1b3c0d7070603d41ac859906cd37e60de81a49817064c1de45e387ea0fc460585e29a0b132c2ec8c870c0a17e46824dcf8546090407c8dce9bef12b46364c038ba6300c648407380e6044a686c39907b227da202c2a9088e072c6864247874a091c26241f7880a07da682cd0509b90d26182834906dd37d621581f69be717f466c4c21984213826f8c18104a537be24685089bdb144461c4deb821217c2687c4cd1a1d37a621d8413196d348e69185f29bcf15d46f34d0f9a1e11fc6438c3b1bcf181c6994d0f87e6343a6f2c17102da01b404e4c6988a231a26d7c4511b5d378e4d3816a976f0a645db4de197162bcc0948a5896530adc0848b2899a306042528cd09bbf0a546624d2f896634ba6eec42d0769376e01a80330769202e22d880a9bb30e5422082f50b8d1256203849484f70a7413d42cd87420b3208ec11d145d167620f84490b390f1e0218045078d155620581f4832b06542aa853c9a4f10e469343bd88720f3c25783bc9acb10c41d8406180c202a408b8d649baf0c041b945ad8b5a11826eac59f06d52d4608a8b509ba70dac1f88c869ba3114c26083c29b9f13442d185a9190e30ec1f982748b2b0b5c2ca85429b9b2e34548815d1629372e019802f03e137260c883c283bb01e421181dc96232b94525812916f12a265448b0d02ba2dea09ac135026e2de2551ca8d162205745c34a6f95462cac0a78a6e9547052c0a38aa296eb2d045ba81551615371e55c8ad502ba298a6e2ca3113f6057450b4dc385ea0db26e0c43d08c932ae0c98caa9a4f0f3c2314b2984fe1014205850909160dd2550c4111a4d2946179836a83f307cc03381f894572a845bc8147165128265288a2b025a04c45044dbf879206041d74a4595c22d4408e8a448b9b100c1ba45978b2e173211cc0b7047117d608485f508160dca6dec0790ab10eb66a983df075932ae2578439079e0ef465584c49b7710c40f28bf3075d36e61da8d53031536de2dd83be8be30744159827e87ef0bcc1fb85c7187616942f84cb199220d041c08cb10c0936d603380868ac315842b74db38832127c1d2434b86e20dcc1a58349860e008a182c349060a0dba6d8c33900b511d61c4837b01ea11d26d7c1cd085610326d6c4a307a2366a6d5c01b003e04322acc227038e15640ee45d18ba2118a692c41d09460f446cd8d2519d528e603c828d147134861578d9b1a06356265bccb7187d339e6908c7319cd366e13384b30989145e22485169983104c660404f85d2013a4e4c0eb139132b625d8cac83c70e5c0f14595870e1652567c2f3159d34de25c8d368a7702fc29d4d7f895a366a0b1c38f02c5359e08b8d669ad3030406e4d2d888a34b2687c3eb1a1d353e1208d4e996703b465942db85da0b6a68cc0e71ad106be0758d18832f06bc0cb46fb851e1bea056c0ad1afd0e8e20883a28a8711042a14cfd852a33f2680c1bf1a01175607285d48b9713442e54b9b80ca2e6a4d3c0ad134d36a622e8097044534de1528d370c01353e0e482a504d933066608d4e9b4f0f8c1f48d0c9b4b02d40444da389520eca6d0c0b31b39335e202840b065d32ce12780d08a47148c0bc4c7599660f620e1c215081901d60e18c7480e701d4039840c98bf119c5f94c0f98be068a0dcc17d0371151e657823d19ad08862138c7a84330884202821882c7058c2a3860d181d367e1a5836e9b3b019c60e4d9b8932352a6ccc48b06dd365602f8d949b2f0f645fac42f17e93656052807c9b2705ec0ca4d659aca01f20fdc0b503f5364619582de83f7006418b808283e307c41ff81fa9b1f150416e4d8d80c201f26c4c0eb0296362229dc0e7027e14ec06d4d8b8a9605e26c4c0bb1391361e06280de9b0b019405680829b070b041aa82d89b0303040b480dc9aff344415989a69afb0d840ab81250de535ee1a183709af3116428345eb80ce17aa68ac03d1a29357e005801300b5346e16282d2809f00f4160804e9a2f11541e1406b81d6345a034c06900d61032173c02905cd0b6e16083b905b530a60b38bfe83d707ac11944eb894e13aa5cdc0ad18390cb6194832d0819084e22c8d5f0a0d08361068213081906ae0d5817b0309272609681731852033a0f9c1f303f202cc04149b78152346a4ccc2b30219265e0368c4a91c726644cb89c904a2258a401c3cf116920061e588e28fff0e5c1cc87ff10060f3c40049a3936e2e6c4d142e785ce14d40674d77806600bc0fc4d0980c201ea4e2c397073a3422405c2b90a11201e4058806933326644b2824912b92666125824f133126de0d981af1329261e4c3812b0232256a4c3c965022a261a4d3c065013906b64d389c5035a26da4d3c1b5035e269a6bac53d01b5359e05480611acd35ce4f6811b131d31162088c449ae30d844bd4d6f8796231a6b6c3cb11811cc61e783d10e6135ae24184e690170f2c4054d69822e02a4030813f1acf01ec6b2c52302e5356e13387008e7710d463d473381ce036a30cc737079a1cca0c7c397073a07040c746178c2e186402d46158c26185402d47398062356a39ac7350e760f2c39c4d6397ee09ba6b0cd61127a04a44b44d61825a04c44934d5f82ce0cba6aec22b08d1356e06180671895356621d84ad187d355e21883ac9aab030406f4c0d894e))) (q (q (ReplayFast.packedGroup 6 0x15e42fe837b01ee13942388272848707040c641d58486075413f42c5884a09e45188ca9058a121c6dc42cf859e0d4a4e7c441187914661a08381096e32e2237c37d083e32ba1f1c067004509b623e846f07de0f8c28c826c8787273c1e14c6987a20f3445f45cd8b9a142260bc34101f20db25dbc4b105ae11045db4823851632d220ec3930839094e1298822980b05dc41c4bd182ee20425dbc3cd1a692bae6328816959f2fa46324a4787a21182431c177104120be4318177105d107620e8aea8f47111422387a2948712b46fb8d0319c91dde5e8814d1559166e1bd828b182d0d6e2cd835a87970f2c3bb4595897616522cec37d0b39289e05b833c939f07041f040fd81fa14ba214c429146112be2578413079e351245ec413077a34fc26e45b385ea16ca306c2b70a0917b62568d071bed179e45783d11151176620f837d09c50b4625482d11aa636c22e0cab3028e2cf22d7c3790b5d16ce2228cb08b6310ec65845af884601e4567458f86f615922b9c37f180915ae1c08c048ad312b427a44c58a22138a23fcd0319210d7e2c98326811f017c047431183d23682129c25311a2032c42b835f116616cc3f7823d0e320c446668d7b052a1e5438c888d00f2042413b8db50ebe290c5138151148d0c462698c11084e0c4445e435f8fde0d7c45e825311a212cc11e8267093a11fc2768c3517ea0a041e481810c1a131223fc267047a094c468835f117a10b426784a70e3212cc44683791822273c140847e80330064069435f8e32094c46880cb10ae16cc3f7823d04420c4624d839f06be0c443ca83a3852a3822188c28d0ad1094e38c825305221fba129c3a31196104c24c84df0bf2160c1298573079230d41af4253911a0e8c465849906fa30e42fd858f0826094c2b583110f2915ae24c837d187217e42c185670ad615ce2f087ee8ad70e8c24c83c906be10c425485b30fde0ebc11e82911be115961a0837f17f90fce6d985b1197d0e8e1d1837d066e22321d1c4b30b6612643f78337111a0a4420f8d4109c9032e065817711a21c6414582690b662eda129c2f305e222cc604889a819705dc11088cb0e3209a425980cb0f2a094c2ba8d3b117a0a5c608425383920a1c2d780f101ee35ec45940cb82ee08844658241096610d426985b30fde0a0424e80cb0aea159c2c18d3b04a6178445e8181079215ca065c1770fde127421a84d3050216cc11088cb094e1a6434b87190482134425983630ebe0e8c4598c09060a35ec44d810301e210f42d783e907e6032c45e81890ae60f242e084c4874705dc38c824109a212cc07b85af07e6032c23f88bc819712742598dad0bda179c2f785650bb20e8c12a833f0592032c1a9447f88fe0d04453447f893a11fc2ec856b0bce094c6df84c4988b0a143f74ad5872e3432518c4d918d10b3617682cc826b04a409a4a11896e369a2a3c4a10a8d15a620e8ceb030615a23c7c3d71869183664285e68993159c2c1825319a21322300ca11170e2b5409b8a308bb7176c2738db70902100c28045db87f20ff46cc85008b67099c3f743eb8b4616a46438c3b07e609ca18fc193063d0f962168dda86c709041518cca86c309042d9435f917a0f44465421b882a37020bbc35f043605dc63e82a51ab20884703435f843605dc15284b3187e11146ac8c091bcd086e152817706be12cc61f83ef06c60f941b082a5096605dc61f83eb07c60fbc63e824109a2086a1f2cd7b060203c42ed4363854a12cc0bb8c3f088a22646cd870886c31c346cd88b086bf126424e87ec8437086c13a85751876321c2ff835f09ba183210dc2a5096605dc63e824106c60d841f2860c82ef1804707860517ee086c1108c111c2205dc3c78c450f1938463898c450e1d383e10d86011c1310d426946019c121804142828b0dfd382625987ed04ce12747044ce997ee314c6744e0d8952355a6aec42b08a23572705cc350792130a622c2a5188938263038583098d3806169835299d333a41b64d9b8516180269dc58319c9343e201831a8bc312746cd45db854a090426882750bc20dbc2ba83eb0bb5339624d8d3a890b121438b445d88ba3392306cc7d07022292242c0f71161086e2428269053107360e684510456086a1f6cc3b0c1a15e428a8341070213f41f6836c8c0312cc24c860099ab0f3c2a144858442343c24e82a5048212146048e00890b0884687849d05020a9412084b3090a18145fb8cd501e235ec7004e07915a0e044504de784422252687cde7054a09041108d0f1c030a043f487e51c023562687c28109660a941208d0f067e2fec11084850c0a2fdc66a8e0581e235ea700c6ff0c0a03dc6b14de7850212cc15282411bce160c13384c69ba730c42738427116d294607b837914a1324e07b8dd28fe70e2c44e44859ab230fc22287f286e70dc41b984851925369e222838b09f9112e223844a8c0309041528da709be180470047c387fa100c234444b888a1f0a1e2c44b078917161ca85c5193d34f60e78d3c99c30234670426384ce098a701c48b0a0138066d38cb68c0317cc1f78c070c0132d60798cb49b6f36dc2734d23885611a2682c26d18e613921f2cd0507ca0fac69184dc9b93114c2608dc89bff104c26e4b1185262c4228bc2ad072a145a6fec035005e0c6a6dbc48506dd05de1438d4e82eb05d402481768b37) (ReplayFast.packedGroup 6 0xa60138065007e00bc625839d072e340405c806b041e012402680a3000201f404e831d065601fc4da89b105820d5401480da80ff02e4024807f0e66036412d89d106aa273203fc04d0a7a14e42bf854900fe046c0ba407f8002263c6c1898a80fb0e7401383971a02019401f802f189602e4035820f009607f410880d10a7e01fc2ab8983130201f46c940d18172009c107804901b201f44d68259135101fe08d85390a9205d203ec25f04b6272a035c027041e012402580a3133e26cc4c6817b027e01ac04e81fd0422277412f819501b101ae06a8049009a000418e832b12f6279406d82c1005314f42bf82d8804f02ac4e080ab100e252c01f807d004e01ac014407d825a046c4b08739130901ae0a589c28053009c01f802f00ca312c05c89c302ea152429c873306aa26bc4df4027807e00bc0328c4b188a25dc1f18985138604540a2800380d614c42a581748003264c01380eb005200044f1834f05a60c2c11888071ac201fc00180d10a96153403e8933185224ea068c99313c60d3c1188d610002201c01380eb02f101fe4c989e3069e08c46b08001100e009c075807f1b16264c4f1834f1ac20004403802701d60b4c185853100fa034449a824f031e24b203fc99313c60d3c1188d610002201c01380eb05a60c2c4a08d8b00fb320c29881af00f9009e4f183990586278c1a78967132600044f1834f12c202ac169830b072e0e741188d61124e009c4b6896301de05e42a58c8300fe07640ed824312b9009e4f1834f12c60bac00089e3069e25840da8231124e009c4c98d61007a02ac4ad400193c60d3c1ed800112da000c4b382e7036e258a173c9930002278c1a7896301de27b449380a9004e0f6c4b68467007a0bac28e400193c60b4c4f683db132600040548941138a24d4496824f066e1ffa000c46700021494299899301d603444e289e3069e25ba001c9e319860b4a000c9e305a627b41cc89510a1e0004657893a80032544287893d132603ac29189e305a60f6c233830b006a149c6ca807d00ba000400182e712ca36244028041135e312c062898a900b0e644028c2d128925964f18953073230b44f349518a46278c16989ed07b6119c1858993006a25042938d951322255401f899713e636244bf450f807a264c075802913c60b4c4f6846706160bac49e850f05ce14c4001807d138a24b46598934927b27b40db81b3126a278c16983db08ce0c2c4c98d95136e076459a89a3041e251a291c9e3069e0b4c4f683db08ce0c2c4c98969127a27bc4d780eb0152279401e82eb0a46365403e89b712a2000c0ec820f05ce2cd44d1452393c60d3c4f68993127a02a44b480eb08ce148a293c0a900d6149c665495b81de1472233c9e3069e264c6b084670622256c4b4813312c9256e4c9812d0256275a233c9e3069e256c4c941ad872e0e740d68d01134502be05784669997045c6c6495b92b6263408a896892b7046c096895a818301040604807815602a4499403b807a00ec4d8480592fe0bac4bc47ff87321ffc4038cb507a22012616c32b1859201e1cc88070ffd331e152825299870e64657c33118590f6e1cb839907b50b4e1cb839b05a527b64f18231872e0e6c118497b93da27941aa897a87c7010406283e28a5714ac03d40c18182312a62ec03f195d0f8e1ce839b005e0f8a107c1bb041e3172614c1b51a29119e1088c2887b7119c1ed4cbf80ca020265cc8a903061e2a4a5c0a70156252a65ac3cd1add31164bb80c112c1068e1cc839d0376068a36ecc450086100420482b30dba31162488c44995f00c41ce839b00da030c0114c8784ee0a62490c41308322482642c3fb1ad532061cc839d037a068a63ec97512fe0ee44bc4c5998b227da4f0c9e10742267262cc9bb077227aa622cc450be126964fb89e307422692622c101020a312a129c253119d30fe42b8c4511a130766af8c1c966b0e5c1ce8b3484630c5c169418d872e0e7401981bf046206324d7c39907360b8a0d8c995074226ba015c02b036214724b7c9a513a6093c4b741e5872e0e740f28b35837e06320d7c003035d265e0628996944728545a681251469285608d81311445157e2af8ad9026228522afc12d026e28d22adc55b0abd0a3e14782930c2d2ca61a08cc28ad3107c24c83cf192e30e21a4c10f02160d0c00d8348895f12642574453888a15a21e3c45309820f1a1a5c2f51961040e182810306950c961488c3c811731bc04583248b9b037c01082de8ac3158446585cd18f20e4418088948b9b17343ac4acf959e0e3c1c58764959f1da41c888ec8b9b173c428456189d2158415b88508ac330243ac84f3912a0e3445044e98a0e124e2018c7888f30424594848d09261732044c083011210ac03443ff88160ffc6fe446b886a13a2105c2650ac2082a1fbc287198d0da6640849484db111c23541c984e614541bd828701ee0bcc0e48a5106d213cc13641c983920a1c2678a51084611e41fb4a1386ee30e227ec28f1a950fbe1be8be087db0e3406b8b34864f0bd42b28c1f064d09d61c0834107da33a413a860507de13f24e7c3411b85125625d89ce88f7135c24a837488e70e4c20c8c59193911b623c846d08e611ec50943dd87320e5c1ee44f7959e17ca235c4f708d611c4685446b987e11ac27b4c3d8826137a144c4b91a6509ce14484210392)) (q (ReplayFast.packedGroup 6 0x10ec1798cb106f218aa068c07f08360e7c36480d9093e03446468649032a15ac36841958d9212dc60486bd088a0e2c27e866a81a31b24068807f01b2004402b88c707c210ec0bd86d118121af416f82f11a5a0f04370417b85e60ddc658407f81b200cc01a805702f61aac5fa807f0db105ee06c8033006a05ec0c286a300ca368c25481570d5e0f2435484990876063e2568031006a0d4c34f8343098611fc350418589e20154018802f004a0044019803500ae2fd419b833107c21b5c36182df0102296c5c78be515ea2f5c5ee80eb01520f4c027417b81b200cc01a8057073e05ec03fc33706620f84666807d18ee2f9203ec4f100fa01fa0bdc49b07260364256817b0bca17cc67286a9191a088432086af17e219920bdc69f01b213345f4858718921a6c60486a101260d041ac84f90a4209743384179894e19b20bac6cf07a21b320abc033006a12a421283b482a70d0c0188035094e0d4a08ec3931911036606c869681e7107c26240d981b218bc068880a81b3047426d813d001a002c30d80d90cfe042c079828b053200c401785708287104c271411d8d2631ec06884eb18c203fe21a829681f7055c0a98b1281b72a3c0aa8a6a81b33184068c031006a0336240848b06a50306569811d168d02fe04b8cd71b5102e633e866d04ce1b8a052c055006200bc02b8b11051e28ac307408f80be0294295808e81471b0c1c086cc81271a7c1c086a08103169c1c586b880ff1b041c586b680fb01f41c0837f0d7d01f636583850d6501ae1c783910d65019625283e4809b010c01f840b0806088a025c04b0c6e0e2c31a404b871e0e4435a4047820209142f8402997d632ec1724027897a1712004c3d1087610642568c6d0c1235fc2f685ef1a71001602680010152029c0138005124a0f6c1078941125e00a449d82c1077200244948047125602fc09f804b05ba1504399404b805224ec1aa893e808f0004014893b05823174493893f02960d546c785d4801302a4002802707b625040538925041e24bc014893b0772011c01f89970011011e0008397073200cc02586d2801300140548027014e2494107892f07b62504014893b07721024248839912560024023893704fa213c1358d811271012e1d0892c808f00140548027014e2494107892f07b62504014893b077200041cb839903ca24b41d088b4801302a4002892b004e029c492820f125e0f6c4a0802912760ee40518001091210042048491072e0e6402581e5125a0e8400480d9127209fc4278509198e20fa004c0050152009c0538925041e24bc496817b00020f6c4a08927017a0454014893b07720b04023804d005a0174032893902860024286858b0a8a0b6c16e80ff06fe24fa032c00107b6250449683a1124e0e5c0b4893f126a05141278746809724ac4938115041e24bc1ed89410812124449b827d0096019449c8169127e271447181450dcd01961cc826b0286213c37483b90126012449d404b841e24bc1ed89410732036449c826b109e0ee44d7893a800b029c00289af129e000401383db12aa0e741cb8d01128e0e841cc804b128a068c4a483b9129a096c41f404b80ca00040538005135e253c160802707b625541ce83971a02251c1d0802f009a028c24483990082016c4a681bb12920ee447b804b0b020b34185833d18d616244a9825307160b72025c17b009a012c2ab85510b5606640d5826707a9019600289af0802101c197402986560122002c00509060004164803f0e72123c1a94005807e00bc0328c4b004e083c1ed839d072e340402380a3091212441cc802900d62f9c04e81fd0422177403f804900fa00144058995133a266c12983b9109e0a9440d407d81720004203848f073225c44b9897512f231f40bd82c1032e213c1ba807d0aa501261cc839b05c10016000807f07420194051806b013a009c5f3802f041e12242478491072e0e6424180c108f6202c4d78253009200144b5895f0102259a002c06517ce1224051809d1016094c2488483091e11ec00083a1027a00fc0178c4b0172083c1cb8399000a094465f89d913562754040c6df0772245a024c081130d0016024804b072e033429785350a3e153c0d58185130626d400286df01fd01fe01383db13ed01ae01383db13ee0e7401383971a020f6c032803f005e312c05c8029063a0cac03580a301a2051403f40d1841e00042448401081212441cc8983130225c44c582db02f603641dc85890a1209fc4c4884f0aae094c154819680ff0e7401383971a020f6c032803f005e312c05c8029063a0cac035849109061224247847b041e012c051800105921004204839901a20364284827f00fe094c04c81fd01b606c41d089e105b6266c1dc8589109e155c152819a81b70e5c3b583810ecd03660b48211013103460008397073225cc63e83a11ae2245a03fc097063a0cac24884830912123c23d84010812142413f825313d600fc0178065189602e4013820f073a0e5c680804713760004160839907720b6c427858500fa266c15482a50f3901f6000802d072e0e640bd83a10a1603ec48b406b8922120c244848f08f6009c1078047014600040168409072e0e644da89a1131e25f44f389f302f601ac16083a107720b6c3b889170b0a05a4285827f01f621c2035c13d0286026410889de805300a409f814b131d) (ReplayFast.packedGroup 6 0x156c0ee409380b20f7a040c34106fe0dec6a3407f86fa1baa03ec37b0dd501de2c1856d0966099c2f0826107923722032c06d0bed00d65748129149d00ce00e8021022500c66668112805f074c04a8076801f15e461d85150bfe0dac1f384e2801b1c6c1bd88d880170d846398bec8013002434b86910102002c3278031001a003c11282270826198424e802f006618fc0f88035050210c426f868b0bf20f442c185e10cdd00360188661001a002c349864f0cfe19bc02bc4130542339a018c0310d1d003e018868f0102198400586910c9e104c250800b001e015c21f819f0cde099c2598cab0ba21a341e48dd0806319840048697010206640188690806b00bc0198c9a806300d41e480310cde32742de85e0806b00d4345807f0016003c02b806500fa1a32032c00b0c9e003c02b83b70342019203fc00b0c9e003c02b84c103421a34032c66f04ce019201ac033006a01fa040c00d0d2501f60cf8c7e80cb064c5c94031806201f202ac0ff09cd00960c98494801b0034032800b00aa015c012865b0c2a08841f08081181a1942040c00b044219641e880090cba176c32a802f06f231ec21a8a5700f218e2012c221004a0e4c4638411087e002437285db0da2133c3158c0d18f613ac355843505020bcc6de8648804b002430d8c0d0d2e176c02b806504420f8400580550d121a0c347823706f20f4463d8baf086a089c31f400981a20024012868f010218fc11380650d16002c02a8057046e00cc3308183172902060688009004a002c02a8057046e111c0178033086a372c62781f5050219fc0e28d370cdd002600482210d2500c601880330492092c56d407d806200cc5cb825115c501ae11f8404804b00243494011855205e2004c06b08be00c40178025002200cc01a8057001202040ca807d01262fd41f08331171e0b7c5f28b9914b62bd45eb80eb17ba06cc054804e812700d40048081032a01f4035843b00661aac24c818f14860f246d186a2810302042548497001201ac0178033014630f4140807d01261aac33583ff17e2354432440938952290c0c286a280fb024c198807c814701ac2fc85f30b062fa405284ad19ca028c6fb40a580d610ec3648c910da10206254800900d6302405285f301022fa40ba40a580ae117c25483e1092e00c40178033187a37fc0528325027604e406c8668814b333430f400980d6015402b80a501ba125c2548dff14260df43128c090c2e188431186270c560e2c00440dd814a01ac21d819501ba05ec0a98dff06fa18920a9c4990da103760ca86c11426128433340a58be62fa42fd85bf00d6104c21d8033006a03746d184a91bb60f240ca843108c6055c11380a50c85037606e8152814b01ac632843b0149055e035843b0016194c0bd865482a717ec2df806b082610ec3348a470cd503762f98be901ba12a40a98157181202040bac6c918921af2040c5f317d217e42c1806b09e2015402b84ad1bee339404041578bf616fc03584130876117c368817508c1054e06e84a902a617cc5f485f90b0601ac0058c650cae36b432d415380d610ec0bd867681bb17cc5f4806b0876002c0ca80dd0caa1b0463280a481bb17cc5f4806b0876002c0bd865318ca19da035c06b0d8e002c0358659088e054c26684b702f61b3c0ca8c0909521aec36b819705e23124323841d0c1101ae0ab81a302a6002c035864d0c72195c0c1800b0c72193426d802f0066184c14e8a3880d7068c06e86450c7601ac64e85f317d2319431e40dd836203745f885f317d2319433d41b180aa015c14781c7088e054c266805500ae327423985fb0bde06c403c830d074e185a0d8cc9d0be62fa463285fb0aba054c0e3841f03be060c32f41a382a6107c0d180d10362339c33041b1885606c41408d77039e19fa0d8c1b101a2111c0d18153083e32dc25b84b90ced06c624f84a101b906ae1be8d048347002c32782af0cdd06660ab868a82f3072c136415399321a3a06ec1570cd103665058a0281a3002c32740b9847a0472040c0810d85029662486751922302433c407f884a0ec2035c2910c210036032868a801706640d1800b02f212a40a986db030601fc3168079005e00cc05c8a368017002c06c81a3092e01fc0cc842303b21e1426f85f317d200343448c090d0a3124343400d81b2186c0e4867e8017036406881a3092e121c0cc8153095a01fc0d58689001a30246f580dd00aa002c6f5809b0846076406c8057051e0a7426f8ca9014a17cc14f837d17d213e4035860e8357068c243819903b2054c1ae829d035506be10f84ef043106ae0e8800d001632a44cc827c83470654344815301b2034403f86870702309c349419b97b229741878be28333015c06c80d102a6066c03f8199034632341f0869301b20ddc5948be30d860f4436341a38c960ddc5948642833700cc01a84a9076a10c431f419980fe18fc64681990d12302434241998616015418e833c832f312430285110c1216fc1c58195092e111420f8d4b18720a041be8dcb044a086c3144195806200d41a1835282a700c401a84a706a60cfc032822102a60344344868b0d1e126c1c980d9095a13345218ce5070217943338d2f0ced034603f80d9006200d436480d10db2019425481570dc60d4c4638343087605ec36840d18d9201fc06c80d10dc608840a988c70da2)))) (q (q (q (ReplayFast.packedGroup 6 0x15464383c701623792254c34d0952015225ec0cd0a0a140415b83f918f60a6202ac055053112a615b860d094b141c2468cec87b700d430e42ed8c020bb4551814b07b50bb6176814f029604b452f42ed9b8a04dc6e342eb85da0bac5ea40ef81d603bc57141df81f6077a24fcb0702962d92143c28705161e4a24dc3df18ea31c402981bd026b05fc09a440583be10146f0449782662ba2248c13916fd11fe55481471665082e156820a88f730d40cc447388e62f8a23ccc3506be0d94239cb6702362e42233c3df0382365a22dc139086204845a142db88b60b6c579811b158d118e2ef80c1023604c44ff445b85b604540968b6085b70b6c5a6443d87f2343a211c1e71ac90d7e06a835e880b108c1be842306f21dba1f1c21117010b761f182dd16fd048e1f1812316f10d7e1b28be283bf1bbc37986f103be1bda0a0ca8b06be050409f8a7081f7036c07d8a85028e2c1a060c405018110c6096813302362b0a063c10f0216031c5fd412f886210f4099812e887b289409d8b6a88632ea45b481311475092622f8327168a092424c8d4317d9102601a82cb8e2e1c4416584af0e290c36186840914f10fd65af814b15fd0f8e1f183f51496045c5ab43e3823204cc1f144238ec60dec3b0441d806a00e21d0c3a1025304a4098812d140900e638b87150e121c2c01c871087630ec45334129947a04a456e441b87f6101c18d43158e221c3438481df0e1504be0978a3c8103126404041e39aae0c540f1411f823e2d1a20bcb15171a05545a54039893232b201bc039006d10260a58ab081ab0b9c06a8b00880b177c5628117141d0ffe077804e87eb04c408d8a1e87cb10c41d6437586ea0f921f6c2c301990f9e38a8d5b0dfd0f9638b87050dfe339c37e43e3825e2882091ca2f02462d1a1edca1902522af21a9c35307ab0a0c148885486a70d4c14587d487a704a40968a5287432dac1d08ac8879707dc0cc42cf859e0f2c526813314ad0f2e097813117910b3e5198b7d02762e220ccc6f70dea1bc437781990df107de0fb82cf025604cc57842cf979204b457341f796fa2b5c09c8b88836f0fe40fb4135836e0b3a01ac035079604d4500813b15a500d601a812f025604cc5074135827204d451743cb945204d456643c7856e05c21e0c3d1079e236a1dbc45f076d039615e80e4876f1cc439a43b581b60d945198b8915222e346be8b4a876304a409689fc874f361c0b843a1826e2892193c3270f210b3e25482cf00450e7e22d821c87230ff42aa43758826104445d436b94aa22621a9c7f710121ff40ef87f88313128461e40e989520eb40c48353078e06da01ec0e701de2c9201bc03d006d03960728ab901d22b2a1b1c363100622e21b3c741044e1cf219fc33f027e051459d433f960a052c5b1414982920cfa02bc7a71116204442380570fbd0d961b28773079e1dc21b2c3d107950d8e1e88d6c86bf2a040a38afc86b32c0c0a78a6886af0f7c1ec81c11bb90d26591814515f10af60758348829305241ab814f163106ee02181bb00b505261ab8a6c81db05245538b83028e2cc2072c0ed01d6039458541c3857a070c15d432585ce0c921abc14702962a5a1a4c0ef01ce2aea19fca87161205745b6424984921e1a193c2270f690c965308abf028e2ada01bc03714e50c8e3c682270f5d0c360a7814716750c0e0b280e2805703bc01542f983fe349a173c0db01f703ec09f814514ed001e190800681b70b9c07d80da85cf29f457b815d1691082e0c9838d05ae082a16ecb8b027628d216dcb8b02422b6216cc34106ae1592169c8550b962082168c1c518850b3614a84ec85971c1c1bb8c090e190a266038be904820a941444265818633ea105c08d08920994105856f07ea0d7a07dc14101f50b0607b819e81ab0354651813f028e2a0a04ac19301290a5e25c84b5096e20ca149c043037a016a013c23d004d0a3e21f843d08721ef213ac33500b509c61c083850e3909b615786fc83430b5c0d0426b842a2c3c20640b98172168a035c28300d509861bd851884bf072c154827084bb34ac2d2425b81860432127cbe91bed092644382270f4d091615b8cce84870aa467b423585e60de41b2415381ee0dec0a9418b85e6284c1bb8d48803f034c00f818a84630bcc6584223816a0cf2107c0670215082615b85a083eb150c6268c4883db0b5c1f641e586f6138c619856483bf12ec16b844106fe0bd41a085910645002600486dc83bb00241a441038012040a0edc00905a1075e0048db083a700246454075801201d20e4c00903ad071600482f8836f002411a40238012008a02dc00900b506ce26c84d7021d06c61be8379116105260a4815b029a2c5a0d1c0f70b35060e21f818283430dfc193419f896e09d20ccc49b176d05d625f8174832f12841924195888216520c7c499117900be181802e830b0adc23c4183882e15620bcc4cb0a8d05d61a0836682e71274690416189362a82027c02d009d001e0ae80e501760d540038d7482af055c5c18b8f02c22a4a0abc15717a60534559415782a2053c553409181220a4c148877e82a70a2c61040ff89ee30e206ec28b06c5036605d80e5059503461be8c38814b0d5429d400d801a0df41bb872c81231bec37f40078a5a15fc048800705b1028e0a7817280d3369404181ed00d102560e382270412) (ReplayFast.packedGroup 6 0x4d40cd86ec8053007c6bc82b719c6001c604834f17d6120422c8d551976117c018846701260f641ab83e5010a00a414d81670812048c0d8805680ab2e445da8be5167e2d9c5ef80ab014900c600f8d79056e04f40038c09069e2fac24084591aaa32ec198802902ce3614018803980aa13aa019c80111bd00c6017829b009d00be0ec8e0d06c62e4401e8a5d1ace2d9a014c5f702d6030c089401f800e00cc6aa801f016600a40178ccd04ca117c65d8bf3186a3444039402f805e007a014c211005200c2019c00708be32ec00f8bf31aaa289c01980c7186a037a019c34f144e10f4280848d016e06ec6718233046e10dc02981bf00660334061816a8063338c6f1401f8062007c0038039199a099401c801f000e117c65d8467006234446b4806680e707ac23980fb06c9019e61a81eb01f611e201cc01f08be088a018c01f000e338c4d38d55016a05ac1e3802980ce030c0188d12803f001c014834f1976117c00f8467087a106c19c8507186a33346b48cbb0072030c6508c9503ba33246d58c2f05a201cc0f54039986a33346068cbb09aa036c04f8b0f185e15f406c401f9976117c00f80930679007e01c83f9000e0ff463c8507005235a41a8834f1976117c261801f01b6332406a401f88be0cf402c8cbb07ca007c1d94039800e00a46b48351069e32ec22f8039194a130c06fcc2301b735ec1da8363026a066450a835e80e70b3c097832707a20c8a014c0291846001a014c02907f2141c15b83fd18f232ec22f807308ce10cc61a843701b30a6c06ac363059e0c52039c0071aaa117c2624029800e0d3c039843d08be32ec1a88039194a139c06c82b70052035206cc007069e117c6aa8ce3006605c2066c31b081605fc0e240738a0e0adc01485010912001c1a7845f19760d4401c8ca509ce135406680c300e6333406ac363059e1022066c0071aaa338c1a7845f006605aa027c2dd081100e61d683d8805300a400340338162130c04e82fd063500a61a884e705310076028833c800f001c00e8029062e0334282830306620c4c63c8cbb006500a6003801d08be088c5f580df03f60332003c01d009e001c0748bea800f117c65d804f08ce0c2c01c801d0052001c17280c7062e035406480b319763674211836281ab035419282e701b6050409683f501b20d62027c01d005202cc26a804f005d021667c85f7010900e600e803917d603a400e80290166135401c804f97d6122422c80688073007401480071976117c01c8467009e0c5c18880b31b3a108c1b283ca809f00e4003845f1976119c0754039805e00a201bc14f029629ea014c01d00522fac074802917d6122422c801d016a001c65d84d5005b347c0874029803a02d401480071976117c1728d11067a00dc0a4830b08ce0c5c18980c9013211fc10b815705d606d4055802d009e05b413b803882db026405582bd04d61472074c317019900a665d80e907da00a2074c01d016a001c65d84d501d22fac22c84891a3e0cc4087c5f7010503a600e80b5000e32ec22f8d11067a119c18b8313063203ac01c8d9d039e085c0748277019a1412074cd9d00ce117c13585eb01d20662075ccbb05b611ea027c32505ce036c0a080eb009e0fd201cc067021e367c085403385b60c52003c01d1976117c671821508ce0844019823303d21cec6668331062e0b944d3800706a60c52019c275006605b2003cbcf154a2dfc5748b2d179a2f1417580a7000d00ce10a8c0d003a084401c8cbb05ee084c1718305006500e622f82151976119c671801d05ca269c01c826b062e085a0b6c01d0422117c10a8cbb08ce338c26a816b02da269c14f8beb08b212046098b9b03c60d8c0fb837484eb007410a8211181a0a62108cce3056e08441e34217842e2bca135c26b092e2b62135c12d0921085e5f18b8b17622abc59c8be117b60bac0558006842b00746c2801d016a344c0b542119af2269a0f5c3b701920662030c06116cd007665d801d03be0cc4666831483bf157c6f040c9861a373204ccb17171e0574549401d88be0d3400e80991af211645f5848d0912070c65d80cd058603220e1c0af04220afc15d81eb19e903265f58cbb18be120422c832f07fa346c1d781bf04ea08e46dd83da818f0f8c62d8b8081330074017c45f144d00761a680e1069a077c1b384d51af211645f58489066a00bc65d845f019a00741d483d8805f09ac301401d86520cd400e806d17fe30bc063401d97d6033401f8489091612346bc8cbb09aa0b6c064801d0576070c10a8217005e02641db86eb026b0cfc20b4099875604d200ecbeb0916120465d8c2f01320bb400e8c311c010d9e0ef8459197617dc5f5848b091a12046bc845f069a0334161832f19ae0ff468d84e707420f7c0de849b073e03241b382ba8743116419783fd19ae2fac2408d7919760ebc60d839f0576139c176836784ee00d420442ed85b60b2a0efc45f069a0cf40588cbb03be0bb465d8315186e1022176c03505da0e842028367185e043c61b829a880b32ec2028c3718f2100c6438506880b043c1d1840483bf0b6c6bd81de883b12942824409859600e21a6c34d09d632ec204834d09d632ec20e434d869a35e415b84a8869b0d3425e44c582d6130e058833c895301542538298869b0d3425484e707f2141c15b8054895312a41a68d8719c6)) (q (ReplayFast.packedGroup 6 0x114c2898cf2818f0aa4091408589320206145837d025d01de063808110aa01dc0ee82b90a06021445241dd914a066c24287b702ff16a461d82d2810b22c4461822f113101de42a88a5119201dc15c880b0a06122c65e88c3113223344458439079e335420a817e80ef01dc1478ccd010901de281829f119a1edc4108d7b01e21fb42e580770ae9021626888c311321edc410888b072a072c0c9841505e2146c2dc84948103031c040884b19762284145889f0872227c0ee88a28103031c10a808510a2104c4268853010221220dfc84f101a21243d081e303260da2042c851037e0ae440585030916213c65e8853010a211a0dfc853101a1e840df884f0326063c666837d108d06fe24c835d042e17e40df42178a060a7c03b87d4842b031c10a8231118e2254456828b06f6085c0e242318516104c1188499187a17ec2dd82370572140c11c81e5047f335445542399122224c1bd84ae846f0a2c24c8c3d0be6301c258823704820d840e187ac846f104c145881303ca205a118c4130516225c0f288ae842b031c00382151016122c65e828b046222fc44a888705ae31e41be82c705322f0a10ac28b042908c6260880b042b231c3d9881d199a002c4434171912e1ed446081cb05420c7c1b040c782e2031c45341dd88260852063c171114a05c406381dd046221a442d88670826315a118c1dd0516223c0fb889c83bb077442540cd86fa03320eec231114212d41458d7b01e20774152881484630a2c4848d7b01e20a5c41982a503b908be16b844106fe0bd412e81c4845b0dec10dc58f042f14542fe8cf2810b0df4042421589320f3c64b84de84270a0c3f641f59a5207d2063c171018d03fe48980cb1075031e07f88a7018e22920d8cc051221031e0d8890310d223b41bd828b018d06c620981b110ce315c42d41b1851606c40fb890502ee20c20fbc37b018d06c6145882911ce0a9425c80f703b903fe45388a501fe21a441a8177118d03fe0fb885b10d61264407868118f23334081840b080621641be80d101fe16642fd87a5053e16fc0d841f7851633340fb837d19de08462f98289102907de46b8177104d05c60b8825281bf037c48e417182e207dc42a41fb905e23f20fbc863119907ae3028c53033722640e288b082e305c40cd8ccd1092211c1c583ee8337214421d819b0c0a314c0f1c8490b1e21320cdcc91189221720b8c1710336231c456849904c1066e145841308760454448819b115d05c61458d7b01e2078c14f817083c712dc27d838b03ba231c0bb882a83bb104c21d8c41196e18142388d62839312dc1bd80f70702336a0e2c37f028d06ae20f81aa838717cc2cf85f909960d041bd8c9282930d0407b837f0292051a0b8cd7b199a361c2618170837f065c6ff87db06fa33343eb40c1850603020dac583093a10441e88247023906c60ce8c510435066e1c58d7e833308ac63781cd1b5e361460d839080ef08f403b417986820dfc0bc8bfc82ff165c23041798a2a37ca0b7c4a1052213940bc85f307e237520b6c5150bfa33ba026ccc119dd011e0048047056610a413c804d0389055e14f85f482ab15dc24a4149847e127426883ea828f03dc4e741418682294208ac0f7022904d60188b84825f11b42ce40c1855203042eb412b86f208c2091ca1117f2097a08fcb5b16fe046c5e54119874e05ba08bc401135e0cba08ac37b1805044e5a181551619043e1b188b718d2231a031c52900c503a6074881d19be1dea079c2f306f216c2075c109039103a642882ab0eb1024604887170f260a343f640df907a032c43740db87622a3206cc81304ce1f8206ac79910f2353c421405b845a08bc02d40cd81e61812063cc5509c217cc2cf8be90bd103065fc8242816f316436a4073954601cc59b8147155902663188037813200dc2e040a3814e028a05aca6f151102ce2678dd8814b0e1c670409f885a1322049c3970589021621c856880d301a4551815102962cba039c14b029e29d2034c777170d019e5d68b1b04b22e9a032ca17026e2ae2030c9fb026e298a02bc5ad074900c61e9803080ab0154138871f07161c9202ac72b0e5e0dfc3914033878200ca027c7190e1a0e04385403d807a013c02a8ad302322b1202ac431024e2afa027c03d08b604ac08f403d807a2b342188ae4807b116c5bc811516ad00c6506813115d900be0608463005e286c09b8abe805f04940908a00805300a45a68b1702aa2e3a016c0b117fd00a624f813f028a2cf200fca231716296408b8b60800f00a400f800718120d3c5f58489091a120422c8d791aaa32ec22f802d186213ac2738c0d199210d46d28031038600ba018c0071aaa007c6bc8c09005200b42758cc9197630c41a78c0d17d6120427384351b4a117c1ec802f06560d8c2398054805f117c1ec83b506be0d8c018402d8052007c0038c09069e2fac244848d08b235e46aa8cbb09aa117c0168bf3038602dc198805700d200bc7068da3037e08e2017c3b506c600f419f8a5d03360182016c029003e001c604834f17d6122424084591976135422f802f0792119c04983d900ae00b41f2804f17d612ac65d8281053630bc0328a23059501961248bb0805f00a400f800718122fac24484591aaa32ec26a8331066a00b402b802f053a013a02bc06504b500be1a78e0d005e0d8c09a4031942a) (ReplayFast.packedGroup 6 0x1f8a023c37b09423364130804680d7302445640278662009a026c4a118121f92023c5f317d2205463287aa804f0dec21d817b0a3212843ef40098012338c023800900160adc28181850b4222c445288cd099e0d043f687b71192230c410849d079e009a023c00919c6002c0048047056e140c122841d0c1a168414080f10956013403588a0809b0dec02688c704362252026c37b082601dc0f2804c80ef104c1a081e506f61fd40b7882c80d70dec451888f093237fc2fd85bf08261eac44f818f05f202ca026c413093213742fd85bb0f52224c6058812808f061444e82b70a06061444882450b420a0445688af093230f42fd85bb047d002603b88d100ee01ac1ae88f50016020402688a5056600241bc8085053a011c4454085866e07346ae86b1037a074a004c4b706820acc0e88009099e0d7444c82f5088a15942d285a30b26022c14e827b1952011c082823b010a22ec08e87ec810b109404983091461013603b88a500ee01ac026806b00ee16cc44c408180ee234403b88a500ee01ac042808106f20cdc445408580d601dc040804d86f212dc1a0835d11ea133c44c82f51892182430386050bde314c1b68121024e23242b387ed1116233441081b5047a0132040c06b00ee112c1a5889880ef01ac03b88a70fde0dec0bc889a80ef01ac03b888f03ee0a443f1407786f616cc13084a10fc101ae005808500d6002c2e788b280d7002c2e7889d010201dc2e780bf0fca31243028511193a062403588ac810302fc04040c18b9e227205fc2810522198c07587e4810b173c458406b915222743c7806a810301dc2e7889d1892181428885d9110101de2e78890809b127412a825704ce06045fa88408073115c10f401f844e1eaa008c1df001f308c00f400b8016129c01c400d895a12e441b400b801621540068ce3001600446048331090a22943db88b1111605fc0a0400d8022002c00688d111d203dc3e9819f1149003660488b08017004400783330016001c428400b85163024198800b0572202c28184ab001a228c24c88a100ee227a006c80b09560ae4281804d001901de0408c3c809b0a2c042837d19de17ec2f985bb0b3e050445680771155003614588c7001a050c2f9859f11120504457400b8516013445188150f56002c43f404d809a12641458085083e0df427285f30b3e301c0a087ad06c2205a042c4b109320a2c4438811110230f412081c2809b231c00684130516132c44487b5103e22bc0a081cb087e0a8417985a508da171a007c0110666003c42b800f187e00444538c090662223402688b2801f004400788511812207412082a5115a0b04450400f8022003c4258c09087621340bd8331108d003e604843b001e0a2c10884130516138c1bd837d06622352007c4b7022a0cc406a800e810317ec2dd807788720f3c1de83bb03220b5405f404d86f60d040b68a50801f0a2c02688b3111a0dec1a080f70316003c238826e809b0a2c0e488ad11020334620401180ee00446358ce3197612ac0268855114a1edc44c882106d6230c2248193077e16dc6298bf7033638142e5404d8b420a7c63584ab1976338c026884b066e0a2c44787ab018e021443f404d8b420a7c65d8ce3010203040df8341051603dc02682f506fe068c1f4857a809b0cdc02640c1909a0a2c44887ad102e03fc455408198d6122c65d8ce3197a0204424884f0f4220344298847032612641be84951bda16da040cc6b091632f42d0829f095632ec67180c10516031c24c8081072a037c40887a701ff064c0aa836081bf0a2c20f837d0b3a13943cd85f30482301c702826e81031ec40408884818f132c40f8889083e05c2060ccbd009b0a2c3d48813112e21f40e58241093206aa008c077009a004406088d110aa22c445288f5113235340a340c1809a031c060884d10960dec2d98848818f094c14580df06f603dc07f888f018e205207fc28b06f603dc1c081110ba60a7c15285a50a2a164c13988130f02111417a808a81bf0134448889d07160a2c14c8bcc81ab0a9440b406b83ea22aa008c01110aa004403b804d00d61f4448a88ff123e071407b85a91876172c422406b80d623d445284b71132071428a860b04861eda035c8f5120e1f2c25b81eb0485004603b804d002201ac060c86f10da219443d8c3f045901ae426837b00d6216c435838502460a443ec406b86f61e8c594834b10c10046008806b114e0a2c44d88cf096205243f7406b8022013406f4011851600440fb806b11de1eec24c81cb0552054a035c37b051612dc1c08b2918021f02008c28b009a224422280c10f8a24140e582a9002212642568477083e106403585e501aa2402060c7ad051612dc1c580c081ab1fc470587fa818f0e1412082a519a503060608c010fc901360268855009a234402681b1009a031c0fd88e9142218145fb88e9066e35ec63c80f107ee03fc3c1828702ee035207fc40708160ff4083845109ae08ac57781030332059c10e817d053207ca063c04d10aa013446881b101fe22646bd80f10426031a07fc79f02ee1f3a026c33701fe04bc42b884b108e0df40268848825f0a443ea40ff825e03fc40a8177114504be0978252833307340ce8198825f0a2c666812f071607741be8299178d07765e88888825f0a2c097837d19de17cc1448812825f234c0bb88248247))) (q (q (ReplayFast.packedGroup 6 0xadc00540478d2a0054023801300c2042c01f8041021303ec318406180121872029c041007e05aa023c61d00120144029810900c2307414a804680c3042400a80d30c62187401f804100c1042600a861d01a600fc020810901f601940264109884e09dc2694043808a010c1eb83c4820f2dd41a4814b027e2d4a082c71504ce1bfa081c0090e2504063f1881504ce228a07bc02f015b1c5c01780ad005e1bfa062c8b90fce099c40c406d80da02d205bcb2b027e2dea043c11b0a75018e05380630145019e5b78067010e1bfa056c2850e09021e0338ba70e02099c38a4067976202b40438133023604c45d58b4f1482030c0048d690b6a019c3a440ad815a2c6c0a58bb2815b04f45d9814f028a054454c8b4f175a35a405680c500da2b7c5d3810b04ee2eac12586fe815b271c6b480cb0251028605087450fc60e1c61387ea8143002437f407781ae0302038c4591c062fea037c1331939013e03780710141006607b80b70ef5004602784a709ce3034008843500ee0062027c221015a129c27383fd1862088463c8719009e1c4c38a8a430e1d03ce00486fc81bf037c01440b781e602da07bc0f301ee1da207fc383071a23ca07bc38f07021db2079c389071e240a002c2d70009031e21580c6818312cc131407180e20302075c7570e92064c3a040df97fe00da06ec02d006d02260588c948003000404440db8002318a06cc0010a6d0356000832c819b000410640cb8002347a063c00118490306000840c817f09b438040a585ae0292042c0f5071202141a28347103d02e60af8b0a816f246c1c1890e806711f401940b38e2a1c140658700810b0e24256849917de11d2034c0dd1039007e00f87888093044c0a2814b15f500ee3ae82910e8900ce25d835a805710bc0ed400586fe0b62000c00105920014021804500d200ac185841b132606b405b402b800a00ec019800100560c3c4a1800500d20fec2008051008a101c01f832f067a02cc234403b88020114203803f065e01a4020897f12aa27a464789f2806701a4022804300820e644f789b313ca25ec042402b872e0e6435686a7079a1a92002cc85132600144f8840107f600ac19d833308d201240c681bb080212242808253080e123c1b7800105920e5c1cc89f518b2269436f891680570e641cd802b06620b84015830b03ae06a405b402b880e0004015830f1286088c6c28116805700cc56a4005932632041cc839707b20ccc024803b07ba07040d48401066e27c4244850104a6101c247836f00020e6c2418e01016e0c3c00288f506fa0152002c0050002279c4d089d1127e0ba401587391ae502de002800113d60ffc4e9403387320e5c01988dd196a2382059c043072e0e74680800105920e5c1cc89a5016d02b60038712813f0314107408587721b12034c05307b901963a2875b04ce1d22030c061141205340ad806500d1018606d808500c100c609a803115a204dc5164095918e20743bd81770e99024e2568d31098d0036006825280af015c3ef408b919a1fb41338820810f2b7c5b7812d17610216098812d13f102066c28331015901e65228079024a04845034079943a04dc5604077886a10cc6da401b834e069400d80590139015e44482671021005e06c88968013005c0058009056e141c1fc8c7a8033006416d402f87aa1f5414587ec802f002411080091862005c0058077074601e401784a7181a31ec2078057011630c4040808506f2221c3ef8889110634944084085801a30c4266808701261fa44508dd3010a2072049c5af188e0d042c6824f1145022e44a888f01e621f202bc8910fca22b445785e7115232e4222849d00ad021e26687df10fe220c40884b7010b0d0405c85648103022c3c040799136229c3ca88b306fe0d0460685af1119006600c8086805f00bc1c28381111d01360268079025a046c560407996a22b82026cb4116e60484565404788d6121c6ef402f8fe6224200bc009002e002a011c02f04ee282200bc221002e0e8c1988093008e36941198085004601e426788c50fde22343ca88cb072a0a3402640238fca22cc456878b102e22ac440828d055e025200bc2210126005c198802280f3111c03c4023808e02141198081013e094a00bc4550732136414a81cf086a33c467e82cd182210342408101020a07e400b8c2b05fe008a040c253088e369403cc08100f22284095888680f301e411388110fbe21fc444826707022e9204fc00d00d61f94456878b102e22bc5758173047a12741468607013e179a011c0231a2e061c1f040938212375a03cc227099e01e44988a3f009a0e0414687e2811712e4267877f0f121e1c3c6823d07020d041c984a30b9208d2042c7b90f661eac3d680f30f4d02063ca878902561e1a03bc10906e50026013800900160adc6bc404d80f20bcc0c140478566025c08c4027804e002402388a50fda23344108267181222c41c08bbe808f2344013c00904a60ccc004800b009a009c02387e2804f0dec0138b29118d011e0058009009a0dec66c85fb0b7e128413080471142158c209843b00ed0136199804c80d71f9440b8267115d013605f806b0fd20134006c4b70019013602687e502ae37a2035c0c100d612dc25080bf082610ec0cb8de90bf617cc14f85bf17d217d457587ad0ac601de1128464808f0dec02387eb1652) (ReplayFast.packedGroup 6 0x2ef2011cd0900f62d5402f80af153d0036057800c803300645fd8acf0ef6243c1c688fa804300045f5401f89321faa00ec70b002702cc02d80070e26007c00e833318f20c1c009401d8e1a02b402d86eb0e0a13443808715097e007200fc05b0009007624c8050800b0aec002401b805a022405a400f856e002e62d8005801e141400285a1000e002c389400f8b42006c00385031af213a4007881c8037006c00085048037001c2818d79003a006c3a187750eca1da400f85b7004a207200fcc530041006e6bc800706ba006c3df88ed10be03fc1538bd28037001c3d98d790a06001c00e8449011a007c427886900360ddc4238031118d007e15380f9154e329c5ae401d8156021c04c808500fa01fc17a80a5183e00fa00dc7a1109e011c42f81a110d1003e007876c802b1bac39087370e5200cc37e400f92061f2447980331231000600a84d5000a13fc19b833b00020adc15a80e1053e01cc0078022802b001415b80e1000e0ad404180150dd603740144015800a001c15b82b5002a130424584f1003a207400d833117f6221c456837d02e9006e40e87b3117e00cc44a4005894a35e400a84c1185e006c0c28209000e020c45f8713112a22b41bd80048037038c65380ed0089005661787ab00360adc00f84d509fe13040488789008210ac02780c7058e010c04d82ef002a01c204dca9517422e8c190888e802b026c00a889f03261d2c0468aab07722ad204dc8eb032620a2038c4c10956019c19b8d2310fe0f240388205040607fc4ac8957013602f40c980a88137107c28d85b9102a327c44f4071937a2a545d08ba3137208041038321017623ac20f85c2808737e460c87c2808313043d5809b102a227c45188a109320404655401f8f56130404887890666010443f809b102a227c45188a10326063c03883771139006e00d80c502022eea00dc01b098204040048b9f0e061bf40c98726803735e404884c1090206e46fc801b0412007c68e81010012010a00dc4c1003602dc062c7530f560ab440a40b7898230646fc8aa7000e0314064808d0e7e02dc3b440c98efa02dc3e340c58f2e23b405bc44d1a4502460ec8c2f003e130444f8c2f0f56071c04d8421099620541048337008a21fc28b8333111d01be0378091000500ce0c984430065012602480b716b1004600880f681170044045402f802200ba048c011012102fe0088c86817b004441c40bb802223c2056c0110e2d02ae008877881530044485409b8022229204cc0111219021e00888f8810b00443e640838022232203fc01110e901f6008892280eb00443f6406d80da042a039c0df0dd501be008829c80c30dec042405b8022002414c80ad0005007e119801e80b302f407e80ce8087010c5e0400589760012029cb1f16e2052c5dc401f803e019a028c24105460d042f1803f0682373a018c195079230d4018404b80120f9a023c74d011a217a016c44d181231e46bd8507060e09dc00982ba805702fc38c401d8ebe00b43a8801d0eaa1d4c65d837f00561d5a016c02d06661d62022c02d0eb200743aa82210eba1d4c3ad8499008a1d3c2b983330ea1011601683370eb100b6008875d003a1d5403e875d003a1d543a980070eb62ca43af40218b1e1baa00ec021003a001c3ac401d804230dc3ae8c090ea2333463c874f060e1d4c63584c10eae1d240098741004a16dc375851108de1d12009c40b003a004c02c87c301360a4c1cf4021805a0044010402d850200b43ac80110eba104c60487510ebe10ec3ad8d7f07161d4a016c02d04421d72016c02d18121d6c24c875f0ea21d4c03f8dfa805b33343a740218dd60084001400d9a7a073c6fa802d03e201140c0800c808b073c022848d184609f2022c1f11a7a06dc0e78df518560f0c1ec8045021e2f02022c1f11a7a06dc0e78df518560f0c1ec81810e760f9c087808b018a2974001813b07e5010e1db8619118d003601a87010e2a1c4c387800d020a0582016c1b7008601140e7848d04fa0c0c26082b703e2319c0dc8df51a7a00b41ec810f019201940758b9c808b06dc28040439bde331201dc08d0e11007e00f88a08047008c01a4021801200ea001c04516fe010c0018b2d00422ba405d89c9179501165bf8003165a052c5e6402196fe000c5968bcd0296039c02280d30042030c6c882df16b6047c552831d00c501165e58b7f00862f340018b2d178a0d540438c2316b5000e5bf8045008e35546c38ae900062d6a023cb7f179a04f40a280e316b501166c3811e808702a452789db0156029c5d58aa51b0a2e6c21b831303c2035406689a68067082c06b838d05ae00ca020c45901b500fe1c18c1680630f341e7887280570b5c1728bdc8027004c02d4027802600aa00ec01303a5005603a801380c218c400e8ccd027a0054009803f0082043407d401d827a00fc02080fb1942302400e80530c3a00c40098015021a026402384db004d00c663c861d008e011402181090132136c17d8027009600c2022c045007e113c180832e8087010c04c804709b618740138630808700fc020807280631874023837d002a004c0848051008a020c319887f0d3a12dc22284f50c0a144402186a705ae034c01840438c3a011c1be810900a603c402186730d4a01bc0b1410981321a62029c03f0082014c08440998c3a00fc02085a10132)) (q (ReplayFast.packedGroup 5 0x1400780030bea0024006802b012e0152009c02b1775001600180070026000400280448027001c0008045001a05640a880e3168100360018012800b014c0a880b8800700040018d55000a011400a800d020d005600280450006355401b4005800a000c6aa8c2302d50016001800103b2059c6aa8b55164e2ddc68c80811491000e14f8001002e1bfc0018005001e0acc079801502d2006438c843f0e2a127404940198032039409e8001039e136413480210162035404e805d00b22b8a00cc00116a900560028017000600040b5801916aa001c0008b77004a03bc00a401980022a7a002c045002e001c0028719071e1c2a001c00302ce0032001c0bf0032059407282b301e6005c00386ff000207645bb8ae3153e000c12880a701462e5c2a581b919062e7c101806703ce008c5244019808a0004003800d01c62a7c0ae8b26802f00240228001000e006c00c815d002e038c026401b8012000426c80cb001a01e200cca9d14ca048409c8a7f017e2a6a00bcb211576048409c8af9017e2c72003c001177d001626c8007004e003c61780050042013c02280290df9003613b84d901960032009c001177500461db8bc0801712a402d800b03660074022802f0022027c06580b48023007400884a90069004600e802f0952016c00580451aaa030c036400b8952002c02d804500223554024400b807a0072000c017002601ac1a1804b0002302403283710022361c003800a8027005c009801900ad005e0458253009601941f3806100d6007c604801702023124302851101a2333402b400b8036002a016cc6f0015009e226800a804310ac0054019866e009a009c08b0026008400b8101005a15cc1268018803f128400f40138202004c254802f000500b6045841f06ee138c2f9859f0aca0402014c3e700762a7a013c0070015001601080048033028403a4015829e018a005c713001600b4013801901060dec07a803110a23054034400b8052232c010800b09e6009a005c027027a00641ae802d0006002c664881d185e008465d801501ea2d92016c02d0e2500c6013801907062282016c08305221fa2014c713004e207425c82b100320e24041837b19b9009e0818044803322b400c85cf008a006400082690ac2231c40e88cb05620d1c303856d114201dc3f44001800200a200cc05b006202541a1801901d2009c40e80950066035c07488c702ee0d1c303856d01821f72013c81d0106231c24c8877048200740168823004e2482019c8c7103a21a40bb890e8063302440e8029098203841728045114222540f688be805b020c4728877083e208a014c4930a01009618e83210b9a) (ReplayFast.packedGroup 2 0x2c0378005001e000c0048001002600340038005001e002400185f5027a000426c81d903fa2a7c0478a490022005422e80d90452344a00ac00900a900460008003001a00b40028009027a07f40ec8a9f011e29240e78cff04fe07540f481ef090e06bc01c8219037a303c008400d800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16916 : (runProg 6 (evenMask 217) (s16916,get4 s16916 0) p16916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h91 h96 h104 h106 h108 h110 h111 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u100 := (R u108 (R u104 (R u68 Z1862 68) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u92 := (R (R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96) u124 124)
  have good : Claims4 f s16916 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5404 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1132,(R Z6733 u80 80),Z1132,Z1132⟩,(R u117 Z2742 117),Z3880⟩,⟨⟨(R Z275 u78 78),(R (R Z5590 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1500,Z6924,Z1500,Z1500⟩,(R u121 Z2930 121),(R Z4388 u107 107)⟩,⟨⟨Z637,(R Z5790 u107 107),Z637,Z637⟩,⟨(R u117 Z1911 117),(R Z7184 u110 110),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3258 u111 111) u128 128),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z864,Z6238,Z864,Z864⟩,⟨Z2413,(R (R Z7457 u80 80) u110 110),Z2413,Z2413⟩,Z3639,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R Z6775 u110 110),Z1180,Z1180⟩,(R u53 Z2762 53),(R Z4006 u78 78)⟩,⟨⟨Z333,(R (R (R Z5621 u32 32) u96 96) u107 107),Z333,Z333⟩,⟨Z1564,(R Z6997 u110 110),Z1564,Z1564⟩,(R u57 Z2953 57),Z4482⟩,⟨⟨Z659,Z5859,Z659,Z659⟩,⟨Z1995,(R (R Z7244 u92 92) u110 110),Z1995,Z1995⟩,Z3359,(R Z4855 u78 78)⟩,⟨⟨Z966,(R Z6390 u111 111),Z966,Z966⟩,⟨Z2576,(R (R Z7617 u64 64) u128 128),Z2576,Z2576⟩,Z3735,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5497 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z6828 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2818 53),Z4142⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R Z7057 u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3036 121),(R Z4590 u107 107)⟩,⟨⟨Z707,Z6022,Z707,Z707⟩,⟨(R u57 Z2095 57),(R (R Z7296 u80 80) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R Z6478 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2660,(R (R (R Z7732 u64 64) u92 92) u128 128),Z2660,Z2660⟩,Z3801,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5539 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1363,Z6885,Z1363,Z1363⟩,(R (R Z2880 u40 40) u64 64),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5698,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1814 u100 100),(R (R Z7124 u92 92) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3181 u64 64),(R Z4698 u124 124)⟩,⟨⟨Z725,Z6122,Z725,Z725⟩,⟨Z2299,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2299,Z2299⟩,Z3540,Z4994⟩,⟨⟨Z1105,Z6602,Z1105,Z1105⟩,⟨(R (R Z2718 u100 100) u124 124),(R (R (R (R Z7850 u64 64) u110 110) u111 111) u128 128),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,Z3841,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5410 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,Z6739,Z1151,Z1151⟩,(R u117 Z2748 117),Z3884⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1509,(R Z6936 u80 80),Z1509,Z1509⟩,(R u121 Z2936 121),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z641,(R Z5807 u107 107),Z641,Z641⟩,⟨Z1919,(R Z7190 u80 80),Z1919,Z1919⟩,(R Z3263 u111 111),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨Z897,Z6258,Z897,Z897⟩,⟨Z2417,(R (R Z7484 u80 80) u110 110),Z2417,Z2417⟩,Z3649,(R (R (R Z5118 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5455 u91 91) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1211,(R Z6783 u80 80),Z1211,Z1211⟩,(R u117 Z2782 117),(R Z4034 u78 78)⟩,⟨⟨(R u4 Z345 4),(R (R Z5626 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1568,(R (R Z7015 u64 64) u128 128),Z1568,Z1568⟩,(R u121 (R u106 Z2980 106) 121),Z4498⟩,⟨⟨Z663,Z5962,Z663,Z663⟩,⟨(R u104 Z2007 104),(R Z7253 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3382,(R (R Z4872 u78 78) u107 107)⟩,⟨⟨Z970,(R Z6406 u92 92),Z970,Z970⟩,⟨Z2598,(R Z7648 u110 110),Z2598,Z2598⟩,Z3741,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5510 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1299,(R (R (R Z6838 u64 64) u92 92) u128 128),Z1299,Z1299⟩,(R u53 Z2822 53),(R Z4178 u124 124)⟩,⟨⟨Z436,(R (R Z5648 u32 32) u96 96),Z436,Z436⟩,⟨Z1712,(R Z7070 u80 80),Z1712,Z1712⟩,(R Z3076 u44 44),(R (R Z4610 u107 107) u124 124)⟩,⟨⟨Z711,Z6050,Z711,Z711⟩,⟨(R u121 Z2126 121),(R (R Z7304 u80 80) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469,(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z6494 u92 92),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2666,(R Z7764 u110 110),Z2666,Z2666⟩,Z3809,Z5288⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5555 u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,(R Z2907 u128 128),(R Z4290 u90 90)⟩,⟨⟨(R u4 Z554 4),(R Z5719 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1822 4),(R (R Z7136 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z3206 u128 128),(R Z4737 u78 78)⟩,⟨⟨Z748,(R Z6154 u110 110),Z748,Z748⟩,⟨Z2319,(R Z7424 u80 80),Z2319,Z2319⟩,Z3568,(R Z5025 u107 107)⟩,⟨⟨Z1116,Z6646,Z1116,Z1116⟩,(R u53 Z2725 53),Z3860,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,(R Z6745 u111 111),Z1163,Z1163⟩,(R u53 Z2754 53),(R Z3978 u78 78)⟩,⟨⟨Z303,(R (R Z5600 u32 32) u96 96),Z303,Z303⟩,⟨Z1519,(R Z6944 u80 80),Z1519,Z1519⟩,(R u121 Z2943 121),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨(R Z649 u78 78),(R (R Z5814 u107 107) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1948 u40 40),(R (R Z7198 u80 80) u110 110),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3331,(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z917,Z6286,Z917,Z917⟩,⟨Z2421,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2421,Z2421⟩,Z3683,(R (R (R Z5124 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5473 u91 91) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1224,(R (R Z6790 u80 80) u111 111),Z1224,Z1224⟩,(R u117 Z2786 117),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5630 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1572,(R Z7034 u111 111),Z1572,Z1572⟩,(R u57 Z3002 57),Z4508⟩,⟨⟨Z667,Z5981,Z667,Z667⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z7264 u64 64) u128 128),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3413,(R Z4889 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6422,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2609,(R (R (R Z7684 u64 64) u110 110) u128 128),Z2609,Z2609⟩,Z3778,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5517 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1305,(R Z6852 u110 110),Z1305,Z1305⟩,(R u117 Z2836 117),Z4206⟩,⟨⟨(R Z466 u42 42),(R (R Z5652 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u106 Z1755 106),(R Z7075 u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4638 u124 124)⟩,⟨⟨Z715,(R Z6086 u110 110),Z715,Z715⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z7349 u92 92) u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3495,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6522 u92 92) u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2677,(R (R Z7791 u110 110) u111 111),Z2677,Z2677⟩,Z3828,Z5312⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5572,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1471,Z6909,Z1471,Z1471⟩,(R u57 Z2918 57),(R Z4322 u91 91)⟩,⟨⟨Z599,(R Z5723 u107 107),Z599,Z599⟩,⟨(R u53 Z1874 53),(R Z7168 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3211,(R (R Z4742 u78 78) u107 107)⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z6170,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7435 u80 80) u92 92),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3589,Z5042⟩,⟨⟨Z1123,(R (R (R Z6698 u64 64) u110 110) u128 128),Z1123,Z1123⟩,(R u53 Z2731 53),Z3868,(R Z5355 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1176,(R Z6760 u110 110),Z1176,Z1176⟩,(R u53 Z2758 53),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨Z328,(R (R Z5606 u32 32) u96 96),Z328,Z328⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z6981 u64 64) u128 128),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u57 Z2947 57),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z655,Z5828,Z655,Z655⟩,⟨(R u104 Z1966 104),(R Z7235 u111 111),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3341,(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨Z941,Z6362,Z941,Z941⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3719,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5479 u91 91) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1234 u96 96),Z6796,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u53 Z2807 53),Z4122⟩,⟨⟨Z387,(R (R (R Z5640 u32 32) u96 96) u124 124),Z387,Z387⟩,⟨Z1599,(R Z7038 u80 80),Z1599,Z1599⟩,(R u57 Z3012 57),Z4530⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3422,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z6445 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2623,(R (R Z7702 u92 92) u111 111),Z2623,Z2623⟩,Z3787,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5523 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1347,(R (R (R Z6880 u64 64) u110 110) u128 128),Z1347,Z1347⟩,(R u117 Z2846 117),Z4238⟩,⟨⟨Z514,(R Z5684 u124 124),Z514,Z514⟩,⟨Z1787,(R (R (R Z7081 u64 64) u80 80) u128 128),Z1787,Z1787⟩,(R u121 (R u117 Z3149 117) 121),(R Z4682 u124 124)⟩,⟨⟨Z721,(R (R Z6099 u64 64) u128 128),Z721,Z721⟩,⟨(R Z2212 u44 44),(R Z7359 u111 111),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3527,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z6558 u111 111),Z1076,Z1076⟩,⟨(R (R Z2713 u100 100) u124 124),(R (R Z7817 u64 64) u128 128),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z3835,(R (R Z5331 u90 90) u107 107)⟩⟩,⟨⟨⟨Z248,(R Z5584 u124 124),Z248,Z248⟩,⟨Z1495,Z6915,Z1495,Z1495⟩,(R u57 Z2926 57),(R Z4338 u91 91)⟩,⟨⟨Z615,Z5748,Z615,Z615⟩,⟨(R u117 Z1903 117),(R Z7177 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3234 u64 64),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6206,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z2357,(R (R Z7449 u80 80) u110 110),Z2357,Z2357⟩,Z3595,Z5052⟩,⟨⟨Z1127,Z6713,Z1127,Z1127⟩,(R u117 Z2737 117),Z3876,(R (R Z5388 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5405 u90 90) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,Z6734,Z1135,Z1135⟩,(R u117 Z2744 117),Z3881⟩,⟨⟨(R Z276 u78 78),(R (R Z5592 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1506,(R Z6928 u110 110),Z1506,Z1506⟩,(R u121 Z2932 121),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z638,(R Z5792 u107 107),Z638,Z638⟩,⟨(R u117 Z1913 117),(R Z7185 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z3259 u128 128),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨Z882,Z6242,Z882,Z882⟩,⟨Z2414,(R (R (R Z7460 u64 64) u80 80) u128 128),Z2414,Z2414⟩,Z3641,(R Z5100 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R (R Z6778 u64 64) u128 128),Z1181,Z1181⟩,(R u53 Z2763 53),(R (R Z4014 u78 78) u107 107)⟩,⟨⟨Z334,(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),Z334,Z334⟩,⟨Z1565,(R Z6998 u111 111),Z1565,Z1565⟩,(R u57 Z2955 57),Z4490⟩,⟨⟨Z660,Z5864,Z660,Z660⟩,⟨(R Z1998 u40 40),(R (R Z7245 u92 92) u111 111),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3373,(R Z4858 u78 78)⟩,⟨⟨(R Z967 u91 91),Z6394,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2581,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2581,Z2581⟩,Z3737,Z5224⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5506 u91 91) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1279 121),(R Z6830 u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2819 53),(R Z4154 u107 107)⟩,⟨⟨(R u65 Z418 65),(R (R Z5645 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z7058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3073 u44 44) u64 64),(R Z4598 u107 107)⟩,⟨⟨Z708,(R (R Z6026 u64 64) u128 128),Z708,Z708⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7297 u80 80),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3441,Z4933⟩,⟨⟨(R u68 Z1015 68),(R Z6482 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2661,(R Z7750 u110 110),Z2661,Z2661⟩,Z3803,Z5266⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5540,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1364,(R Z6886 u80 80),Z1364,Z1364⟩,(R Z2881 u64 64),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5699 u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z7127 u64 64) u92 92) u128 128),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z3182 u64 64),(R Z4722 u124 124)⟩,⟨⟨Z728,(R Z6126 u92 92),Z728,Z728⟩,⟨Z2308,(R Z7395 u111 111),Z2308,Z2308⟩,Z3543,Z5000⟩,⟨⟨Z1108,(R (R Z6626 u64 64) u128 128),Z1108,Z1108⟩,⟨(R u53 Z2721 53),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3854,(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5412 u90 90) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z6740,Z1155,Z1155⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨Z281,(R (R Z5596 u32 32) u96 96),Z281,Z281⟩,⟨Z1510,(R Z6938 u80 80),Z1510,Z1510⟩,(R u121 Z2937 121),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R Z646 u78 78),(R Z5809 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1924,(R (R Z7191 u80 80) u92 92),Z1924,Z1924⟩,Z3319,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107)⟩,⟨⟨(R Z911 u90 90),Z6266,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2418,(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),Z2418,Z2418⟩,Z3651,(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5460 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1212,(R Z6784 u80 80),Z1212,Z1212⟩,(R u117 Z2783 117),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R u4 Z351 4),(R (R Z5627 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1569,(R (R Z7021 u64 64) u128 128),Z1569,Z1569⟩,Z2999,(R Z4502 u124 124)⟩,⟨⟨Z664,Z5966,Z664,Z664⟩,⟨(R u104 Z2010 104),(R Z7254 u111 111),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3384,(R (R Z4875 u78 78) u107 107)⟩,⟨⟨(R u4 Z973 4),Z6410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2605,(R (R Z7651 u64 64) u128 128),Z2605,Z2605⟩,Z3756,(R (R (R Z5238 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1300,(R Z6844 u110 110),Z1300,Z1300⟩,(R u117 Z2833 117),Z4182⟩,⟨⟨Z440,(R (R Z5649 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1734 u42 42),(R (R Z7071 u80 80) u92 92),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4618 u107 107)⟩,⟨⟨Z712,Z6054,Z712,Z712⟩,⟨(R u121 Z2128 121),(R Z7305 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u53 Z1038 53),(R Z6498 u92 92),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2667,(R (R (R Z7765 u64 64) u110 110) u128 128),Z2667,Z2667⟩,Z3823,Z5290⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5556 u107 107) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1450,(R Z6902 u80 80),Z1450,Z1450⟩,(R u57 Z2914 57),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u4 Z557 4),(R Z5720 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1828 4),(R Z7141 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z3207 u110 110) u128 128),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z6158 u111 111),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z2320,(R (R Z7430 u80 80) u110 110),Z2320,Z2320⟩,Z3570,Z5030⟩,⟨⟨Z1117,(R (R Z6650 u64 64) u128 128),Z1117,Z1117⟩,(R u53 Z2726 53),Z3861,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,Z6746,Z1165,Z1165⟩,(R u53 Z2755 53),(R Z3982 u78 78)⟩,⟨⟨Z322,(R (R Z5603 u32 32) u96 96),Z322,Z322⟩,⟨Z1520,(R (R (R Z6945 u64 64) u80 80) u128 128),Z1520,Z1520⟩,(R u121 Z2944 121),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R Z650 u78 78),(R (R Z5815 u107 107) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u104 Z1954 104),(R (R Z7199 u80 80) u111 111),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3335,(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨Z935,(R (R (R Z6346 u64 64) u80 80) u128 128),Z935,Z935⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7490 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5476 u91 91) u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1230 u96 96),(R Z6791 u80 80),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u117 Z2787 117),Z4076⟩,⟨⟨(R u68 Z372 68),(R (R Z5631 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1593,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1593,Z1593⟩,(R u57 Z3003 57),(R Z4518 u107 107)⟩,⟨⟨Z668,Z5982,Z668,Z668⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z7271 u64 64) u128 128),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3415,(R Z4890 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z6434 u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2610,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2610,Z2610⟩,Z3780,(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1310,(R Z6865 u110 110),Z1310,Z1310⟩,(R u117 Z2843 117),(R Z4218 u107 107)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5660 u124 124),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1761 u100 100),(R (R Z7078 u80 80) u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 (R u117 Z3136 117) 121),Z4674⟩,⟨⟨Z716,(R Z6090 u111 111),Z716,Z716⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7350 u92 92) u111 111),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3500,(R (R (R Z4982 u32 32) u96 96) u107 107)⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2684,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2684,Z2684⟩,Z3829,(R (R Z5325 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5573,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1472,Z6910,Z1472,Z1472⟩,(R u57 Z2920 57),(R Z4324 u91 91)⟩,⟨⟨Z602,Z5728,Z602,Z602⟩,⟨(R u53 Z1879 53),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3231,(R Z4743 u78 78)⟩,⟨⟨(R Z780 u48 48),Z6178,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z7440 u80 80) u92 92) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3591,(R Z5044 u124 124)⟩,⟨⟨Z1124,(R Z6702 u111 111),Z1124,Z1124⟩,(R u53 Z2732 53),Z3873,(R Z5369 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R Z6764 u80 80),Z1177,Z1177⟩,(R u53 Z2759 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z329,(R (R Z5607 u32 32) u96 96),Z329,Z329⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6982 u92 92),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 Z2948 57),Z4470⟩,⟨⟨Z656,Z5834,Z656,Z656⟩,⟨(R Z1975 u110 110),(R (R Z7237 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3352,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z942,Z6366,Z942,Z942⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7580 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3721,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5480 u91 91) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z6819,Z1235,Z1235⟩,(R u53 Z2808 53),(R Z4126 u90 90)⟩,⟨⟨(R u1 Z389 1),(R (R Z5641 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7042 u92 92),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u57 Z3013 57),Z4538⟩,⟨⟨Z672,Z6002,Z672,Z672⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z7290 u111 111),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3425,(R (R Z4898 u78 78) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2634,(R (R (R Z7704 u64 64) u92 92) u128 128),Z2634,Z2634⟩,Z3789,(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z5533 u107 107),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1349,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1349,Z1349⟩,(R u117 Z2847 117),(R Z4242 u124 124)⟩,⟨⟨Z515,Z5693,Z515,Z515⟩,⟨Z1788,(R (R Z7094 u64 64) u128 128),Z1788,Z1788⟩,Z3158,Z4686⟩,⟨⟨Z722,Z6106,Z722,Z722⟩,⟨Z2215,(R (R Z7361 u64 64) u128 128),Z2215,Z2215⟩,Z3528,(R (R (R Z4988 u32 32) u96 96) u124 124)⟩,⟨⟨Z1088,(R (R Z6568 u64 64) u128 128),Z1088,Z1088⟩,⟨(R Z2715 u100 100),(R (R (R Z7829 u64 64) u110 110) u128 128),(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3837,(R Z5332 u90 90)⟩⟩,⟨⟨⟨Z249,(R Z5585 u124 124),Z249,Z249⟩,⟨Z1497,(R (R Z6916 u64 64) u128 128),Z1497,Z1497⟩,(R u57 Z2927 57),(R Z4346 u91 91)⟩,⟨⟨Z619,Z5749,Z619,Z619⟩,⟨(R u117 Z1905 117),Z7178,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z3235 u64 64),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6218 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2358,(R (R Z7450 u80 80) u111 111),Z2358,Z2358⟩,Z3596,Z5053⟩,⟨⟨Z1128,(R Z6716 u80 80),Z1128,Z1128⟩,(R u117 Z2738 117),Z3877,(R (R Z5394 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5408 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1136,Z6736,Z1136,Z1136⟩,(R u117 Z2745 117),Z3882⟩,⟨⟨Z277,(R (R Z5593 u32 32) u96 96),Z277,Z277⟩,⟨Z1507,(R (R Z6931 u64 64) u128 128),Z1507,Z1507⟩,(R u121 Z2933 121),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z639,(R (R Z5793 u107 107) u124 124),Z639,Z639⟩,⟨(R u117 Z1914 117),Z7186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z3260 u111 111) u128 128),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z888,Z6246,Z888,Z888⟩,⟨Z2415,(R (R Z7470 u80 80) u110 110),Z2415,Z2415⟩,Z3644,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5443 u91 91),Z35,Z35⟩,⟨Z1182,(R Z6781 u80 80),Z1182,Z1182⟩,(R u117 Z2780 117),(R Z4018 u78 78)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1566,(R (R Z7000 u64 64) u128 128),Z1566,Z1566⟩,(R u121 Z2977 121),Z4492⟩,⟨⟨Z661,Z5954,Z661,Z661⟩,⟨(R Z2001 u40 40),(R Z7246 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3375,(R (R Z4868 u78 78) u107 107)⟩,⟨⟨(R Z968 u91 91),(R (R Z6398 u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2582,(R (R Z7640 u92 92) u111 111),Z2582,Z2582⟩,Z3738,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5508 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z6835 u92 92) u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2820 53),Z4166⟩,⟨⟨(R u65 Z424 65),(R (R Z5646 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),(R Z7064 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z3074 u64 64),(R Z4604 u107 107)⟩,⟨⟨Z709,Z6034,Z709,Z709⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7299 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3446,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨Z1023,Z6486,Z1023,Z1023⟩,⟨Z2662,(R (R Z7753 u64 64) u128 128),Z2662,Z2662⟩,Z3805,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5541,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1367,(R Z6890 u92 92),Z1367,Z1367⟩,(R (R Z2883 u40 40) u64 64),(R Z4266 u90 90)⟩,⟨⟨(R u4 Z548 4),Z5704,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7133 u110 110),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3183,(R Z4726 u124 124)⟩,⟨⟨Z743,Z6130,Z743,Z743⟩,⟨Z2316,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2316,Z2316⟩,Z3564,Z5008⟩,⟨⟨Z1113,(R Z6638 u110 110),Z1113,Z1113⟩,⟨(R u53 Z2722 53),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3858,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z6741,Z1158,Z1158⟩,(R u117 Z2752 117),Z3886⟩,⟨⟨Z301,(R (R Z5597 u32 32) u96 96),Z301,Z301⟩,⟨Z1517,(R (R Z6942 u80 80) u110 110),Z1517,Z1517⟩,(R u121 Z2938 121),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R Z647 u78 78),(R Z5812 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1931,(R Z7192 u80 80),Z1931,Z1931⟩,Z3323,(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨Z913,(R Z6278 u110 110),Z913,Z913⟩,⟨Z2419,(R (R Z7486 u80 80) u111 111),Z2419,Z2419⟩,Z3671,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5461 u91 91) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1215,(R Z6786 u80 80),Z1215,Z1215⟩,(R u117 Z2784 117),(R Z4042 u78 78)⟩,⟨⟨(R u68 Z361 68),(R (R Z5628 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1570,(R (R Z7031 u110 110) u111 111),Z1570,Z1570⟩,(R u57 Z3000 57),(R Z4504 u124 124)⟩,⟨⟨Z665,Z5974,Z665,Z665⟩,⟨(R u104 Z2013 104),(R (R Z7256 u64 64) u128 128),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3386,(R (R Z4880 u78 78) u124 124)⟩,⟨⟨(R u4 Z976 4),Z6414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2607,(R (R Z7659 u64 64) u128 128),Z2607,Z2607⟩,Z3763,(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5513 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1301,Z6846,Z1301,Z1301⟩,(R u117 Z2834 117),(R Z4190 u90 90)⟩,⟨⟨Z461,(R (R (R Z5650 u32 32) u96 96) u124 124),Z461,Z461⟩,⟨Z1735,(R Z7072 u80 80),Z1735,Z1735⟩,(R u57 (R u53 Z3116 53) 57),Z4626⟩,⟨⟨Z713,(R Z6058 u92 92),Z713,Z713⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3471,Z4975⟩,⟨⟨(R u117 Z1053 117),(R Z6506 u92 92),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2668,(R (R (R Z7767 u64 64) u111 111) u128 128),Z2668,Z2668⟩,Z3826,Z5308⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5558 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1469,Z6905,Z1469,Z1469⟩,(R u57 Z2916 57),(R Z4306 u90 90)⟩,⟨⟨(R u4 Z560 4),(R Z5721 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1834 4),(R Z7154 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z3208 u110 110) u128 128),(R Z4739 u78 78)⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z6162,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z2321,(R (R Z7431 u80 80) u111 111),Z2321,Z2321⟩,Z3575,Z5032⟩,⟨⟨Z1118,(R (R Z6690 u110 110) u111 111),Z1118,Z1118⟩,(R u53 Z2728 53),Z3862,(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R (R Z6747 u64 64) u128 128),Z1169,Z1169⟩,(R u53 Z2756 53),(R Z3984 u78 78)⟩,⟨⟨Z323,(R (R Z5604 u32 32) u96 96),Z323,Z323⟩,⟨Z1535,(R (R Z6970 u64 64) u128 128),Z1535,Z1535⟩,(R u121 Z2945 121),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z653,(R Z5816 u107 107),Z653,Z653⟩,⟨Z1957,(R Z7200 u80 80),Z1957,Z1957⟩,Z3337,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124)⟩,⟨⟨Z938,Z6350,Z938,Z938⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7511 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3686,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5477 u91 91) u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1232 u96 96),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u117 Z2788 117),Z4080⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z5638 u32 32) u96 96),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1594,(R (R Z7036 u64 64) u128 128),Z1594,Z1594⟩,(R u57 Z3010 57),(R Z4520 u107 107)⟩,⟨⟨Z669,(R Z5986 u92 92),Z669,Z669⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z7275 u111 111),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3417,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u4 Z989 4),(R Z6438 u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2611,(R (R Z7687 u64 64) u128 128),Z2611,Z2611⟩,Z3784,(R (R (R Z5244 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5519 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1311,(R (R Z6878 u110 110) u111 111),Z1311,Z1311⟩,(R u117 Z2844 117),Z4222⟩,⟨⟨Z493,(R Z5672 u107 107),Z493,Z493⟩,⟨Z1765,(R (R Z7079 u80 80) u111 111),Z1765,Z1765⟩,(R u121 (R u117 Z3142 117) 121),Z4676⟩,⟨⟨Z718,Z6094,Z718,Z718⟩,⟨Z2207,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2207,Z2207⟩,Z3503,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z6542,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2690,(R (R Z7802 u64 64) u128 128),Z2690,Z2690⟩,Z3830,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5582,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1473,(R Z6913 u110 110),Z1473,Z1473⟩,(R u57 Z2921 57),(R Z4326 u91 91)⟩,⟨⟨Z603,Z5730,Z603,Z603⟩,⟨(R u53 Z1885 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z3232 u64 64),(R Z4745 u78 78)⟩,⟨⟨(R (R Z781 u32 32) u48 48),Z6182,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R Z2346 u110 110),(R (R (R Z7441 u80 80) u92 92) u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3593,Z5047⟩,⟨⟨Z1125,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1125,Z1125⟩,(R u53 Z2735 53),Z3874,(R (R Z5370 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,(R Z6768 u92 92),Z1178,Z1178⟩,(R u53 Z2760 53),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z330,(R (R (R Z5617 u32 32) u96 96) u107 107),Z330,Z330⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z6988 u92 92) u110 110),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u57 Z2950 57),Z4472⟩,⟨⟨Z657,(R Z5836 u124 124),Z657,Z657⟩,⟨Z1977,(R Z7238 u92 92),Z1977,Z1977⟩,Z3353,(R (R Z4850 u78 78) u107 107)⟩,⟨⟨Z956,Z6374,Z956,Z956⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7586 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3722,(R Z5217 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5487 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R Z6825 u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2809 53),(R Z4130 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z5642 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7049 u110 110),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z3014 57),(R Z4542 u124 124)⟩,⟨⟨Z705,(R Z6014 u110 110),Z705,Z705⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3427,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6447 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2635,(R (R (R Z7717 u64 64) u92 92) u128 128),Z2635,Z2635⟩,Z3791,Z5263⟩⟩,⟨⟨⟨Z175,Z5534,Z175,Z175⟩,⟨Z1353,(R (R Z6883 u64 64) u128 128),Z1353,Z1353⟩,(R u117 Z2848 117),Z4250⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5694,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1789,(R Z7114 u110 110),Z1789,Z1789⟩,(R Z3179 u64 64),Z4690⟩,⟨⟨Z723,Z6114,Z723,Z723⟩,⟨Z2295,(R (R Z7369 u64 64) u128 128),Z2295,Z2295⟩,Z3531,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z1100,(R Z6586 u110 110),Z1100,Z1100⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R (R Z7831 u64 64) u111 111) u128 128),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3839,(R Z5336 u90 90)⟩⟩,⟨⟨⟨Z250,(R (R Z5587 u32 32) u96 96),Z250,Z250⟩,⟨Z1498,(R Z6917 u80 80),Z1498,Z1498⟩,(R u57 Z2928 57),(R Z4362 u91 91)⟩,⟨⟨Z620,(R Z5750 u124 124),Z620,Z620⟩,⟨(R u117 Z1907 117),Z7180,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3237,(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z6222 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2368,(R Z7451 u80 80),Z2368,Z2368⟩,Z3613,(R Z5064 u107 107)⟩,⟨⟨Z1129,(R Z6727 u110 110),Z1129,Z1129⟩,(R u117 Z2740 117),Z3878,(R Z5395 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5409 u90 90) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1139,(R Z6737 u92 92),Z1139,Z1139⟩,(R u117 Z2747 117),Z3883⟩,⟨⟨(R Z279 u78 78),(R (R Z5594 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1508,(R Z6934 u80 80),Z1508,Z1508⟩,(R u121 Z2934 121),(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨Z640,(R Z5794 u107 107),Z640,Z640⟩,⟨(R u117 Z1917 117),(R (R Z7187 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R Z3261 u111 111) u128 128),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨Z891,Z6254,Z891,Z891⟩,⟨Z2416,(R (R (R Z7483 u80 80) u110 110) u111 111),Z2416,Z2416⟩,Z3647,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5445 u91 91) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,(R (R Z6782 u80 80) u92 92),Z1186,Z1186⟩,(R u117 Z2781 117),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1567,(R (R Z7008 u64 64) u128 128),Z1567,Z1567⟩,(R u121 (R u106 Z2978 106) 121),Z4496⟩,⟨⟨Z662,Z5958,Z662,Z662⟩,⟨Z2003,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2003,Z2003⟩,Z3376,(R (R Z4871 u78 78) u107 107)⟩,⟨⟨(R Z969 u91 91),Z6402,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2585,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2585,Z2585⟩,Z3739,(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5509 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1290,(R (R Z6836 u92 92) u111 111),Z1290,Z1290⟩,(R u53 Z2821 53),Z4174⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R Z7067 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3075 u44 44) u64 64),(R Z4606 u107 107)⟩,⟨⟨Z710,Z6046,Z710,Z710⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7303 u80 80) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3467,(R Z4946 u90 90)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6492 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2665,(R (R Z7763 u110 110) u111 111),Z2665,Z2665⟩,Z3806,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5551 u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1398,(R Z6897 u110 110),Z1398,Z1398⟩,(R u104 Z2904 104),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u4 Z551 4),(R Z5717 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1817 u107 107),Z7135,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3205 u110 110) u128 128),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z745,Z6142,Z745,Z745⟩,⟨Z2318,(R (R Z7397 u64 64) u128 128),Z2318,Z2318⟩,Z3566,(R Z5023 u107 107)⟩,⟨⟨Z1114,(R Z6642 u111 111),Z1114,Z1114⟩,(R u53 Z2724 53),Z3859,(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5422 u91 91) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z6744 u110 110),Z1161,Z1161⟩,Z2753,(R Z3974 u78 78)⟩,⟨⟨Z302,(R (R (R Z5599 u32 32) u96 96) u107 107),Z302,Z302⟩,⟨Z1518,(R (R Z6943 u80 80) u111 111),Z1518,Z1518⟩,(R u121 Z2942 121),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R Z648 u78 78),(R Z5813 u107 107),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1942,(R Z7194 u80 80),Z1942,Z1942⟩,Z3327,(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z914 u90 90),(R Z6282 u111 111),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2420,(R (R (R (R Z7487 u64 64) u80 80) u111 111) u128 128),Z2420,Z2420⟩,Z3675,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5462 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1218,(R (R Z6789 u80 80) u110 110),Z1218,Z1218⟩,(R u117 Z2785 117),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1571,(R (R (R Z7033 u64 64) u110 110) u128 128),Z1571,Z1571⟩,(R u57 Z3001 57),Z4506⟩,⟨⟨Z666,Z5978,Z666,Z666⟩,⟨(R Z2029 u111 111),(R Z7261 u110 110),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3412,(R Z4882 u78 78)⟩,⟨⟨(R u4 Z980 4),Z6418,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2608,(R Z7683 u110 110),Z2608,Z2608⟩,Z3776,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5516 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1302,(R (R Z6847 u64 64) u128 128),Z1302,Z1302⟩,(R u117 Z2835 117),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u106 Z1746 106),(R Z7073 u80 80),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 (R u53 Z3122 53) 57),Z4634⟩,⟨⟨Z714,Z6074,Z714,Z714⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7342 u64 64) u128 128),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3493,(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6517 u92 92) u110 110),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2671,(R (R Z7768 u64 64) u128 128),Z2671,Z2671⟩,Z3827,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5565,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1470,Z6907,Z1470,Z1470⟩,(R u57 Z2917 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u4 Z563 4),(R (R Z5722 u107 107) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1871,(R (R Z7167 u110 110) u111 111),Z1871,Z1871⟩,(R Z3209 u110 110),(R Z4740 u78 78)⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z6166 u64 64) u128 128),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R (R Z7433 u64 64) u80 80) u128 128),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3577,Z5034⟩,⟨⟨Z1122,(R Z6694 u110 110),Z1122,Z1122⟩,(R u53 Z2729 53),Z3866,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,(R Z6749 u80 80),Z1172,Z1172⟩,(R u53 Z2757 53),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨Z327,(R (R (R Z5605 u32 32) u96 96) u124 124),Z327,Z327⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z6979 u111 111),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,Z2946,(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z654,Z5823,Z654,Z654⟩,⟨(R u104 Z1963 104),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3339,(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z940,(R Z6358 u92 92),Z940,Z940⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3716,(R Z5139 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5478 u91 91) u107 107) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1233 u96 96),(R Z6795 u92 92),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u117 Z2789 117),(R Z4088 u107 107)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z5639 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1595,Z7037,Z1595,Z1595⟩,(R u57 Z3011 57),Z4522⟩,⟨⟨Z670,Z5990,Z670,Z670⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z7287 u110 110) u111 111),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3420,(R Z4894 u78 78)⟩,⟨⟨(R u4 Z990 4),Z6442,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2613,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2613,Z2613⟩,Z3786,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5520 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1313,(R Z6879 u110 110),Z1313,Z1313⟩,(R u117 Z2845 117),Z4230⟩,⟨⟨Z512,(R (R Z5677 u107 107) u124 124),Z512,Z512⟩,⟨Z1782,(R Z7080 u80 80),Z1782,Z1782⟩,(R u121 (R u117 Z3148 117) 121),Z4678⟩,⟨⟨Z720,(R (R Z6097 u64 64) u128 128),Z720,Z720⟩,⟨(R Z2210 u44 44),(R Z7358 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z6554 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2693,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2693,Z2693⟩,Z3833,(R Z5328 u90 90)⟩⟩,⟨⟨⟨Z225,Z5583,Z225,Z225⟩,⟨Z1476,(R Z6914 u111 111),Z1476,Z1476⟩,(R u57 Z2922 57),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z609,Z5738,Z609,Z609⟩,⟨(R u117 Z1900 117),(R Z7173 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3233 u64 64),(R Z4746 u78 78)⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z6186,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z2356,(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),Z2356,Z2356⟩,Z3594,(R Z5048 u124 124)⟩,⟨⟨Z1126,(R (R Z6710 u64 64) u128 128),Z1126,Z1126⟩,(R u53 Z2736 53),Z3875,(R Z5371 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,Z6769,Z1179,Z1179⟩,(R u53 Z2761 53),(R Z4002 u78 78)⟩,⟨⟨Z332,(R (R (R Z5620 u32 32) u96 96) u107 107),Z332,Z332⟩,⟨Z1553,(R (R (R Z6991 u64 64) u92 92) u128 128),Z1553,Z1553⟩,(R u57 Z2951 57),(R Z4478 u107 107)⟩,⟨⟨Z658,Z5837,Z658,Z658⟩,⟨Z1990,(R Z7239 u92 92),Z1990,Z1990⟩,Z3355,(R Z4851 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z6386 u110 110),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2560,(R (R (R Z7587 u64 64) u92 92) u128 128),Z2560,Z2560⟩,Z3733,(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5494 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z6826 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2810 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u1 Z398 1),(R (R Z5643 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1603 u96 96),(R Z7053 u80 80),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z3015 57),Z4550⟩,⟨⟨Z706,(R Z6018 u111 111),Z706,Z706⟩,⟨Z2083,(R (R Z7292 u64 64) u128 128),Z2083,Z2083⟩,Z3428,(R Z4912 u107 107)⟩,⟨⟨(R u68 Z1008 68),Z6466,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2639,(R (R (R (R Z7731 u64 64) u92 92) u111 111) u128 128),Z2639,Z2639⟩,Z3799,Z5264⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5538,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,Z2859,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5695 u124 124),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7117 u64 64) u128 128),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z3180 u64 64),Z4692⟩,⟨⟨Z724,Z6118,Z724,Z724⟩,⟨Z2296,(R Z7380 u111 111),Z2296,Z2296⟩,Z3538,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z1101,(R Z6590 u111 111),Z1101,Z1101⟩,⟨(R (R Z2717 u100 100) u124 124),(R (R Z7832 u64 64) u128 128),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z3840,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z254,(R (R (R Z5589 u32 32) u96 96) u107 107),Z254,Z254⟩,⟨Z1499,(R Z6921 u92 92),Z1499,Z1499⟩,(R u57 Z2929 57),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z621,Z5752,Z621,Z621⟩,⟨(R u117 Z1909 117),Z7181,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3255,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨Z859,Z6226,Z859,Z859⟩,⟨Z2412,(R (R (R Z7452 u64 64) u80 80) u128 128),Z2412,Z2412⟩,Z3620,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨Z1130,Z6732,Z1130,Z1130⟩,(R u117 Z2741 117),Z3879,(R Z5403 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16916 ok16916)
