import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 1153030369009254462) (lf 90117)) (node (lf 12013854883) (lf 1135001672419213340) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 954862083089530932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893027) (lf 1022431475763118118) (lf 893027) (lf 893027))) (node (node (lf 1646745) (lf 125353386082309) (lf 1646745) (lf 1646745)) (node (lf 3020201997) (lf 1026937269984591900) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 6493974566855176880140) (lf 17248919761) (lf 17248919761))) (node (node (lf 1204243) (lf 837765197128482862) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7600977379558972555294) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 8412679184486756958292) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 1026937272199315540) (lf 32437673631771) (lf 32437673631771)) (node (lf 8388976669) (lf 7896161321232462676012) (lf 8388976669) (lf 8388976669)) (node (lf 2105561) (lf 140752723230734) (lf 2105561) (lf 2105561)) (node (lf 3260687) (lf 1153025968546758682) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 837768490630152220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 954865381221548086) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1022425979412856888) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 112159112134684) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 1035953265466703900) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197967) (lf 1135009369000984634) (lf 13893197967) (lf 13893197967)) (node (lf 974899) (lf 140752253452300) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1026919677798285319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9298122870339612098590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 1144031961552732246) (lf 14564384919) (lf 14564384919)) (node (lf 2072827) (lf 7674674278363839266836) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236557) (lf 138547391594586) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 837765192095285294) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 990896382364074016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3441003) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 6040240156) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1135023662652096566) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 1022431477910601798) (lf 2072813) (lf 2072813))) (node (node (lf 43433863667727) (lf 138547391594524) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 9371720695450234617886) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 954875277229064268) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 6789095451536813932558) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 139646903238710) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716906541208) (lf 9297942734051098345516) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048106303450790821912) (lf 9372081023002843512934) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529086) (lf 7305604289999667413014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 17044242358287) (lf 138547391594616) (lf 17044242358287) (lf 17044242358287)) (node (lf 516129) (lf 9371900848231422787630) (lf 516129) (lf 516129)) (node (lf 9003074085041039229092) (lf 1022425977399590938) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 7231952429390097743908) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335889) (lf 3539321) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 954875276826345500) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 139646433427510) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 140753059471464) (lf 1958119) (lf 1958119))) (node (node (lf 2214731789) (lf 783720902088310828) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 837756396002263070) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 990888684574605326) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797333) (lf 954875280114745420) (lf 2214797333) (lf 2214797333)) (node (lf 483357) (lf 7896044227642150830124) (lf 483357) (lf 483357)) (node (lf 1761487) (lf 124809334849548) (lf 1761487) (lf 1761487)) (node (lf 3416479) (lf 1153025968278323222) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 1035914782559158300) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 98962086740020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 124809335013408) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 1153029268558086192) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 1153035867104346182) (lf 155655)) (node (lf 88253503491431971867082756) (lf 837765192095219740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 963869284357554228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007727) (lf 140752723427366) (lf 1007727) (lf 1007727))) (node (node (lf 1006739467) (lf 86870478536732) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1144030862041055260) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 8486457139288823463994) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886961) (lf 990879888347234316) (lf 17248886961) (lf 17248886961))) (node (node (lf 1812127763) (lf 95666438078510) (lf 1812127763) (lf 1812127763)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 116556286345300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295513) (lf 6789095454835348815892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50031738740763) (lf 1135023663256404052) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 963864884297777196) (lf 4228341791) (lf 4228341791)) (node (lf 2105505) (lf 1022405086275698708) (lf 2105505) (lf 2105505)) (node (lf 3227925) (lf 1153040262198132762) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 963869282075574300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 1135009369000722486) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 124809335210040) (lf 1859755) (lf 1859755))) (node (node (lf 80999653353768227677749252) (lf 116557292929052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169870) (lf 126451891093532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 6789068429939049660430) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 98964099989511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 1134993975838195742) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1135024762164019286) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 1153025968144105492) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946378253) (lf 125353252028516) (lf 1946378253) (lf 1946378253)) (node (lf 69823216607263) (lf 95665565122606) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 1022425977131155478) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 990900780410650656) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 139646432886812) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 117655797940278) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 140752723689542) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938911371) (lf 139646903238684) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 9297942726354516951070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 990876589946519566) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546408279848181766) (lf 954865384644313146) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959775259) (lf 7822230229749414133804) (lf 3959775259) (lf 3959775259)) (node (lf 14564368585) (lf 1022399588180606988) (lf 14564368585) (lf 14564368585)) (node (lf 17249067199) (lf 6789122477532624715798) (lf 17249067199) (lf 17249067199))) (node (node (lf 10551816850933027127318) (lf 1144052852877934716) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 466993) (lf 1026916379263713326) (lf 466993) (lf 466993)) (node (lf 1892455) (lf 138003474497562) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 990893084231794726) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 1035940071326973980) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 7896125300132025040954) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 1152999579327774732) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 918828890909671468) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 86869472100382) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486623764) (lf 8412679181188222074958) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1135041811574325428) (lf 990893082621181966) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972959257) (lf 1026932874152804428) (lf 5972959257) (lf 5972959257)) (node (lf 3959791645) (lf 9297996777246626889772) (lf 3959791645) (lf 3959791645)) (node (lf 1695903) (lf 1022399588314824718) (lf 1695903) (lf 1695903)) (node (lf 3383707) (lf 6789122479731647971354) (lf 3383707) (lf 3383707))) (node (node (lf 10671546511) (lf 783720896249823260) (lf 10671546511) (lf 10671546511)) (node (lf 55531042086981) (lf 7896044232040197341236) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1022408385884373028) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 140752253747248) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 140752254009424) (lf 548883)) (node (lf 99517413499043) (lf 963865983540641820) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 1144013269855060020) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 1022435874480783408) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 95660598853639) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907620) (lf 117655797940252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920481182758551566) (lf 8412679170193105797178) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1153052362330144944) (lf 6789194529629104635916) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10403094675) (lf 98964972421172) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 9298086841542593069086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9371972926716181774420) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 6789122476433113088020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776331) (lf 1026938369496236039) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 1135001672419590188) (lf 8523341879) (lf 8523341879)) (node (lf 14832771233) (lf 1022425976996937748) (lf 14832771233) (lf 14832771233)) (node (lf 3211543) (lf 6789194540624220913696) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 98964099989532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 1135019264605519926) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1022431477373730878) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 6040027143) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155307) (lf 139646433427484) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513254010252492816) (lf 1135009369001230394) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007219) (lf 5903633721598635327502) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235091) (lf 1144013270325116980) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136281) (lf 9298185920734395400222) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 1135033558256894042) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975708) (lf 990906277163565076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946329101) (lf 1144039658738401380) (lf 1946329101) (lf 1946329101)) (node (lf 140200551768223) (lf 9371783754641110941742) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280612) (lf 1044959918186889238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1153035864554209312) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 963872580610506780) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 138546787336246) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 140752723771472) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842263877932630150) (lf 837756401169678366) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 7527082316872943042590) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586627) (lf 9298122895628379537484) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 7231844330904412749838) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 1026922978548154426) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 810742498980167724) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558312547387064346) (lf 1022408384273760268) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17249067261) (lf 7969714098252183502870) (lf 17249067261) (lf 17249067261))) (node (node (lf 88521357615247) (lf 86865042718748) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441185969377509408) (lf 9371981913024715604014) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563297027211302) (lf 1022413883174158368) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522881) (lf 140752253665318) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 954876376337989660) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 9298077849736501100602) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 1153002877862707212) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 94566926204972) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 7822257243650597011486) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 1135020364117262414) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 1153029266276384782) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 1144026464464650316) (lf 12416393367) (lf 12416393367)) (node (lf 434205) (lf 7896125292435443646508) (lf 434205) (lf 434205)) (node (lf 17114521759) (lf 1022408384407977998) (lf 17114521759) (lf 17114521759)) (node (lf 3260681) (lf 7674566195271317061658) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 918828887084204060) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 9297996781644673400884) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 1022435873675477028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244369) (lf 7969876246530466807864) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 95665565057052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1135006070466347060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 140752723509296) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 8925921308) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280693858444) (lf 126450683035676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 9371909862027747311674) (lf 14027448519) (lf 14027448519)) (node (lf 1153051262549885104) (lf 1153029266142167052) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12013723795) (lf 954862085975212084) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 1144030862041350228) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024123) (lf 990883187419037716) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 1135024762163740677) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638576148511) (lf 1135001672419835948) (lf 34638576148511) (lf 34638576148511)) (node (lf 17248755873) (lf 1044959918052671508) (lf 17248755873) (lf 17248755873)) (node (lf 3326231) (lf 7010591498306157215776) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3539303) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 112155286749212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 113257751363638) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 140752723623998) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891648401540) (lf 126452897726492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 7895981169550786134046) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712335) (lf 7896134317226884448332) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 7305586271203111387150) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 117656670355510) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416614568) (lf 1134993975838441502) (lf 12416614568) (lf 12416614568)) (node (lf 66526426882121) (lf 9298194966416557129828) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884832141422) (lf 5903651740395191353366) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636831121435) (lf 1144040758115811430) (lf 34636831121435) (lf 34636831121435)) (node (lf 1144019321196232862) (lf 7896161322331974303790) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 1022407285701640218) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 140752253616160) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335879) (lf 3424633) (lf 335879) (lf 335879)) (node (lf 15637749925) (lf 102262634922012) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1144039658134208566) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 140752723837016) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 86870345056286) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 810734800385507358) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 1144026463994593356) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 1153009475066789902) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 94564040228908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353237) (lf 1022421578413490188) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 7010591492808599076886) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282383) (lf 954849988058529820) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 837768490630168628) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1022424878290599968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342661) (lf 1153022671488221232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 24741897609229) (lf 1135020364117164060) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 927843783860142138) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936113) (lf 6789095450437302304780) (lf 17248936113) (lf 17248936113))) (node (node (lf 14026940557) (lf 1135001673023848492) (lf 14026940557) (lf 14026940557)) (node (lf 3825639445) (lf 8486340030305348829214) (lf 3825639445) (lf 3825639445)) (node (lf 134704738771141) (lf 9371981930616901648462) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1153040261392826382) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 1144027563976278094) (lf 14563877013) (lf 14563877013)) (node (lf 1024029) (lf 7896134299634698403884) (lf 1024029) (lf 1024029)) (node (lf 1810641) (lf 1022431474152505358) (lf 1810641) (lf 1810641)) (node (lf 3244301) (lf 1153018271965249562) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 94564040146972) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 918833288083767348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 1022413883576811558) (lf 15638257833) (lf 15638257833)) (node (lf 3424597) (lf 990910677626060856) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 1153035866567475262) (lf 155653)) (node (lf 8338730055520019054755) (lf 1144008871808172060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 954862085102796852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 893003) (lf 1022435873809694758) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 126452897726469) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1035944469373550620) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 9371873833230728282170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919729) (lf 6789122472035066576908) (lf 17248919729) (lf 17248919729))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7822338308443889827870) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 963886876543598676) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029859676187) (lf 1026937269984591879) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 954857685043019820) (lf 1564735) (lf 1564735)) (node (lf 1777825) (lf 140754333843470) (lf 1777825) (lf 1777825)) (node (lf 3326223) (lf 990900780007997466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 918833285130780700) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 963872580610506806) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 112159246352412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 125352379449372) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 1144016568389943354) (lf 13893165199) (lf 13893165199)) (node (lf 811091) (lf 5534689832924518449166) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9371909846634584522782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 8486529212276024311894) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 7969822183543728963604) (lf 2089211) (lf 2089211))) (node (node (lf 2214830107) (lf 139646903238746) (lf 2214830107) (lf 2214830107)) (node (lf 34638307647519) (lf 954858784151748654) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876195) (lf 1022408384944848918) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 1153025968949411872) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 125351036895260) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1144030862041055286) (lf 14564335817) (lf 14564335817)) (node (lf 1941709) (lf 1022435875957178438) (lf 1941709) (lf 1941709))) (node (node (lf 81604190059559036492267526) (lf 138546786828295) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 783713200205316126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712329) (lf 8412670172889455689804) (lf 1712329) (lf 1712329)) (node (lf 1728691) (lf 7010456380421731205134) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 139647037456438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 810742494550982700) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 1144052852273938552) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249067255) (lf 7969687076654419230742) (lf 17249067255) (lf 17249067255))) (node (node (lf 34636696870935) (lf 138546787581959) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228325425) (lf 963865983809404974) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 1022431474957811738) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 990888686185218086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 963882476215304220) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1144052852273938486) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089199) (lf 5903597691702104670220) (lf 2089199) (lf 2089199))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 954849988058726430) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 954876378753957966) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1153018271159943182) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410069) (lf 963882479369502796) (lf 3825410069) (lf 3825410069)) (node (lf 1024059) (lf 837764094731173932) (lf 1024059) (lf 1024059)) (node (lf 2089175) (lf 1044959917515800588) (lf 2089175) (lf 2089175)) (node (lf 3449251) (lf 990900779739562006) (lf 3449251) (lf 3449251))) (node (node (lf 10671579279) (lf 86869471903772) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 98964100005940) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 138003474546720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 1153030368069730352) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 1153040265150922822) (lf 155659)) (node (lf 88255274378863047984037892) (lf 918829986595848220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 1022418282294476848) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 94567060045852) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 117653784674332) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9298113878533520130106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 1153009474932572172) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422773267) (lf 1135002772535476270) (lf 3422773267) (lf 3422773267)) (node (lf 828761849185206420) (lf 927828390697353246) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 1135023662652145748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66527500640313) (lf 7969687075554907602964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 1144030862511161428) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 963864886311043116) (lf 8523341883) (lf 8523341883)) (node (lf 14832836817) (lf 1022407285298987028) (lf 14832836817) (lf 14832836817)) (node (lf 3277077) (lf 140752253567002) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 98962086723612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 1144016568389681206) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 1044959920468590648) (lf 2056363) (lf 2056363))) (node (node (lf 81000833945388945089052676) (lf 117653515763717) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 1135033558256893980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 1035930176930496570) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056437) (lf 990873291411587086) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 98965107179572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 1144001175227154462) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 9372081014206750490710) (lf 16577650887) (lf 16577650887)) (node (lf 139104664527069) (lf 7969876226739257507860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 125352379449351) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911243935) (lf 1135002771930923054) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 1022431474689376278) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153030366995988512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 918836583665713180) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1135024762163740726) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1022435876628267088) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198828687) (lf 139646432673799) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 9371729702649489375262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 9371900864724097204300) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 1153006176531857422) (lf 8121131109) (lf 8121131109))) (node (node (lf 118208171548823) (lf 963872583764852794) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124557991190806554) (lf 7896017206044386557996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 1022401787203895308) (lf 14564368537) (lf 14564368537)) (node (lf 17114783935) (lf 7010483406417541988374) (lf 17114783935) (lf 17114783935))) (node (node (lf 10551816850933027127310) (lf 774706000279355420) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 466977) (lf 95665565417518) (lf 466977) (lf 466977)) (node (lf 57731273252903) (lf 1044959918455324698) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 112158239719452) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 918836584605384762) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 6789068428839538032652) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 927836090164428844) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1134993975837900830) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 963883578008715342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1153022669206519822) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 112159112495180) (lf 5973155865) (lf 5973155865)) (node (lf 8389091373) (lf 9371783753541599313964) (lf 8389091373) (lf 8389091373)) (node (lf 2089119) (lf 1022401787338113038) (lf 2089119) (lf 2089119)) (node (lf 3178761) (lf 7010483408616565243930) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 810742494416699420) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 837768492777685044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500754985) (lf 1022418281489170468) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457359) (lf 1153049059767681072) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 140752254074968) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 95663551791132) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 1026919679140855860) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 124809335144496) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 95666571690012) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 1135024762163740700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 8486466146488078221370) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1071986469257216176) (lf 1153018271025725452) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 9371873817837565493278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 9298194957620464107604) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 7969714097152671875092) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 837756402512576650) (lf 1035945570965700694) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228243487) (lf 1144008871808548908) (lf 4228243487) (lf 4228243487)) (node (lf 17248788641) (lf 1022431474555158548) (lf 17248788641) (lf 17248788641)) (node (lf 3227927) (lf 7010555469509138186272) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 1135006070465789980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 124809335259198) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 9060433948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 1144052852273938460) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513254010118275088) (lf 1144016568390189114) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023651) (lf 6789077437138304417806) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 102263507337270) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639541) (lf 9371972897029367824414) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 1144040757645852762) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910172) (lf 1153035863748902932) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1302559) (lf 126451891093511) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 7822347324439237607470) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 140747555495958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 990910676015448096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 102260621656092) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 139646433181750) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 124809335472216) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581174406) (lf 927828389891653637) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 7600869293167915466782) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 9371909871923351961676) (lf 6107586579) (lf 6107586579)) (node (lf 8389566549) (lf 7305631307199385174030) (lf 8389566549) (lf 8389566549))) (node (node (lf 963857191877664902) (lf 102263507845178) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998078634) (lf 9297969755648862617644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558312547386998810) (lf 1022413881831981068) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249067261) (lf 990879889018322966) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282395) (lf 837756396002066460) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 1135002771931463726) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 828750299010629664) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 7010591507102250238000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 963883575726948380) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 9371864826031473524794) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936169) (lf 5903633720499123699724) (lf 17248936169) (lf 17248936169))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 7896044219945569435678) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1144027563506221134) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1153030365788028942) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 963883578881130574) (lf 14563877015) (lf 14563877015)) (node (lf 1024053) (lf 9298077842039919706156) (lf 1024053) (lf 1024053)) (node (lf 17114456223) (lf 1022413881966198798) (lf 17114456223) (lf 17114456223)) (node (lf 3293449) (lf 7969714100451206758426) (lf 3293449) (lf 3293449))) (node (node (lf 2214846493) (lf 927836086473162780) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182403) (lf 9371783757939645825076) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757367775272) (lf 124809335046180) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260753) (lf 990899682509619256) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1135002771930857500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 1144013269855305780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 140749300523056) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 9060139036) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8053800988) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 1026922976333479994) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 990900779068473356) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 963869285229969460) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 9371900839435329765406) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384979) (lf 9372081013107238862932) (lf 14564384979) (lf 14564384979)) (node (lf 1040507) (lf 990888684977258516) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 1135024762768031830) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 9372080991117006307372) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248690337) (lf 140752723279892) (lf 17248690337) (lf 17248690337)) (node (lf 3162395) (lf 7674674284960909033504) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155205) (lf 3260777) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 113254932594716) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1135020364117164086) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 124809335308356) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 8053293063) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 774706003366477854) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432137) (lf 9298086866831360507980) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 990874390923231246) (lf 2056403) (lf 2056403))) (node (node (lf 954862087049461892) (lf 125353251864630) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416614552) (lf 9372080983420424912926) (lf 12416614552) (lf 12416614552)) (node (lf 66526426865737) (lf 1135032458745413732) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 6789095455934860443670) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022421519) (lf 1144040757645852679) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650795946142) (lf 954858784554647598) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307497435301) (lf 1022408385213284378) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408175) (lf 6789149506826970382372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 1135009369000722460) (lf 12416589993) (lf 12416589993)) (node (lf 927853687049044106) (lf 126451891093558) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 127558584336488) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 1134993975837704197) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 810734802398773278) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 9298194953222417596492) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 1153011674090078222) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1135001672419295276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 1022425976460066828) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 990893083158052886) (lf 3195139) (lf 3195139))) (node (node (lf 10805829775) (lf 963857187447488540) (lf 10805829775) (lf 10805829775)) (node (lf 13624729795) (lf 927840484519755828) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1022425977802244128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 990896383437815856) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 3288703013) (lf 1144027563506122780) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 8412643141396086767674) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 7969687071156861091852) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879587985) (lf 1135001673158066220) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 837756400163045406) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 1135020364117508174) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 140752253468686) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 963886877416013908) (lf 12416458905) (lf 12416458905)) (node (lf 3557138461) (lf 927836087278747692) (lf 3557138461) (lf 3557138461)) (node (lf 2105565) (lf 1022435872199081998) (lf 2105565) (lf 2105565)) (node (lf 3260685) (lf 7010591495007622332442) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1026915279751708700) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 1022418281623388198) (lf 15638241481) (lf 15638241481)) (node (lf 3473749) (lf 1153040264211398712) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 140752253861950) (lf 548869)) (node (lf 1351717) (lf 810743593928343580) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 124809335062566) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 8926461959) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 116556286296092) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 7896161328929044070458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 7674566187574735667212) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812111379) (lf 954858787440328750) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 7896125284738862252062) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 9298122900026426048596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 7969669061156398088212) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 116557159006292) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 954857687056285740) (lf 4228341815) (lf 4228341815)) (node (lf 2105553) (lf 1022399588717477908) (lf 2105553) (lf 2105553)) (node (lf 3178773) (lf 990906277566218266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 927840484519739420) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 102260621656118) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1022435875017654328) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 113258757996572) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 1135032458745249820) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040714383) (lf 8486529196882861523002) (lf 16040714383) (lf 16040714383)) (node (lf 679987) (lf 5682263785514463297550) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 98964099989509) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 1026907583170691102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134471) (lf 9298185951520720978006) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 990893083023835156) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 1035953267547095140) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672815) (lf 963865983540707374) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1022418280549646358) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 7674737335355692335136) (lf 3244321) (lf 3244321)))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 8053506076) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 117653784674358) (lf 15638077641) (lf 15638077641)) (node (lf 1941677) (lf 124809335324742) (lf 1941677) (lf 1941677))) (node (node (lf 81605370651179753903570950) (lf 138547525812252) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 6862972508620426952734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712273) (lf 8486457149184428113996) (lf 1712273) (lf 1712273)) (node (lf 9224480056518695862450) (lf 7231817309306648477710) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 927843786880041018) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341787) (lf 6862999537914772619308) (lf 4228341787) (lf 4228341787)) (node (lf 12691900403601361141784) (lf 1022395190134030348) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304358953151) (lf 990876590483390486) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870927) (lf 139646903238776) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325409) (lf 963865985822670894) (lf 4228325409) (lf 4228325409)) (node (lf 9003056068993060733092) (lf 1022435873004388378) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 1153018272770555942) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 3020251171) (lf 112156226453532) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531386436) (lf 7600977394952135344186) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958095) (lf 7674485122781442850828) (lf 1958095) (lf 1958095))) (node (node (lf 5435957261) (lf 94566925910060) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 963857187447685150) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 9298113889528636407886) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 7010591488410552565774) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 112159112249420) (lf 5972893717) (lf 5972893717)) (node (lf 3959857197) (lf 8486340038001930223660) (lf 3959857197) (lf 3959857197)) (node (lf 1761439) (lf 140752723214348) (lf 1761439) (lf 1761439)) (node (lf 3514795) (lf 990906277297782806) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 1134993975837704220) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 1135006070465806388) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1044959918857977888) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 1153035865627951152) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3211609) (lf 140752253927494) (lf 286731)) (node (lf 88255274414894044026257412) (lf 927837185984806940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 98964100300852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 1022421580829409328) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 95660598853637) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 1026938369496236060) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9371900854828492554298) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 6789140486433576091660) (lf 17248690353) (lf 17248690353))) (node (node (lf 5570256915) (lf 1144009971790233646) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319140) (lf 8412643126002923978782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 1144030862041104468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164312) (lf 990876590349172756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85231410240267290920763402) (lf 117656670388310) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309039) (lf 9298122878036193493036) (lf 4228309039) (lf 4228309039)) (node (lf 17248788697) (lf 1022408384810631188) (lf 17248788697) (lf 17248788697)) (node (lf 3326229) (lf 6789140497428692369440) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 1026919677798285340) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 954875276826345526) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 140749837197368) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017453136398098436) (lf 117656670355484) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943849737030778894) (lf 1144040757645852700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 9298194943326812946490) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 1153002877996924942) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237060) (lf 1135006071070359604) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825655833) (lf 8486529181489698734110) (lf 3825655833) (lf 3825655833)) (node (lf 14430036119) (lf 1035953265466703962) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345131228) (lf 990900779605344276) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830101) (lf 1135032459349426276) (lf 2214830101) (lf 2214830101)) (node (lf 140200551866543) (lf 1144009971319881774) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 1022435872735952918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 7969930276531855818784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 927843783054671900) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 125351037190198) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 124809335406672) (lf 16980484301) (lf 16980484301))) (node (node (lf 6420178585566483398790) (lf 139647037456412) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 810734797969588254) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 963882476483821644) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 6789122473134578204686) (lf 8121131093) (lf 8121131093))) (node (node (lf 711652314142883974) (lf 963872583899070522) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276715) (lf 810742496966901804) (lf 105015911276715) (lf 105015911276715)) (node (lf 977398781112287384) (lf 1022405085738827788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114718399) (lf 7231844335302459260950) (lf 17114718399) (lf 17114718399))) (node (node (lf 10551816850933027094542) (lf 783713199668314140) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 401441) (lf 1135002771931217966) (lf 401441) (lf 401441)) (node (lf 108203214782563847118798918) (lf 1022407286104293408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 990896382766727206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 1135019264605519900) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849541) (lf 8486421110491804434490) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 7969660049559096819724) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 954857687928700972) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1144001175226859550) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 9298122896727891165262) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 990896381156114446) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 112158239719431) (lf 10268893333) (lf 10268893333)) (node (lf 8389091357) (lf 7600977387255553949740) (lf 8389091357) (lf 8389091357)) (node (lf 17114521807) (lf 1022405085873045518) (lf 17114521807) (lf 17114521807)) (node (lf 3211529) (lf 7231844337501482516506) (lf 3211529) (lf 3211529))) (node (node (lf 12819095695) (lf 94561624227868) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943860034904068) (lf 8486340042399976734772) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 1022425978070679588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490127) (lf 7305766438277950718008) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 1026916379263352860) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 9371972909123995729972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 1044959919931719728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 98964972404764) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907596) (lf 1144031961552699420) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 963872582892437562) (lf 14027448523) (lf 14027448523)) (node (lf 1153052362329948336) (lf 7231952416195958210572) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161191059) (lf 918833288956182580) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 954849988461625374) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104419557713788998) (lf 9371981933915436531796) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543862660726840) (lf 990879888884105236) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86871821664394) (lf 117655797940229) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341871) (lf 9298185928430976794668) (lf 8523341871) (lf 8523341871)) (node (lf 17248755921) (lf 1022435872601735188) (lf 17248755921) (lf 17248755921)) (node (lf 3277079) (lf 7674638256163890004000) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 1144013269854748700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 113255738097718) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 138003474792510) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 125353251864604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 6641602572536254922782) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 9372080998813587701818) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 7010438366023221690382) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 112159112134710) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 9298194927933650157598) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 138546787582042) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 1153040261795479572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022454295) (lf 1135033558861054054) (lf 18144022454295) (lf 18144022454295)) (node (lf 139650796044462) (lf 7896134300734210031662) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132933) (lf 140752723296278) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 1153040262600785952) (lf 3211559) (lf 3211559)))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 1026922976333217820) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1035953265466703926) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 1044959922616074328) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574514024582) (lf 954849991347306526) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 7822230222052832739358) (lf 11879702697) (lf 11879702697)) (node (lf 14430150867) (lf 1035940071327088716) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 7674566188674247294990) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 102263642062906) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004372998078618) (lf 9371756731943835041836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696388194831515674) (lf 828739303894351884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105599) (lf 1153009475603660822) (lf 2105599) (lf 2105599))) (node (node (lf 10805829787) (lf 918821190502694940) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 1144009971320422446) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 1022418281220735008) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 7674674293757002055728) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384581) (lf 3383707) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 113255738097692) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 7822347331036307374138) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927409) (lf 7969669056758351577100) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805715085) (lf 1035922481221517356) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 837756398149779486) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 9298185947122674466894) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800679) (lf 1153035863346249742) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 963883579015348302) (lf 10805780629) (lf 10805780629)) (node (lf 368669) (lf 9371864818334892130348) (lf 368669) (lf 368669)) (node (lf 139652339712158) (lf 1022421578547707918) (lf 139652339712158) (lf 139652339712158)) (node (lf 3326217) (lf 990879889286758426) (lf 3326217) (lf 3326217))) (node (node (lf 10625473221738958618640) (lf 954857684640038940) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257893) (lf 1044959919126413348) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 1153029269094957112) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1144009971319816220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 9372080995515052818484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 140754334122032) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 102263507337244) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 138546787336220) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448463) (lf 1035930175722438714) (lf 14027448463) (lf 14027448463)) (node (lf 958547) (lf 990906276626694156) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 98964972716084) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8412679154799943008286) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 117655797973078) (lf 14564384967) (lf 14564384967)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 1135024762163740679) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576082975) (lf 810743596478529582) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153042465383121056) (lf 1022401787874983958) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3408159) (lf 990893083829141536) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 116553870131228) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 116554273030198) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1044959921273897028) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 9060679708) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221903) (lf 8486276979910565527582) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712333) (lf 9371873843126332932172) (lf 1712333) (lf 1712333)) (node (lf 2056371) (lf 1153003977508569102) (lf 2056371) (lf 2056371))) (node (node (lf 954862087250813060) (lf 8926462006) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716906541208) (lf 7822203208151649861676) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426865689) (lf 9372081021903331885156) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884832141374) (lf 7010456384819777716246) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 34636831121431) (lf 1144040758250029158) (lf 34636831121431) (lf 34636831121431)) (node (lf 516153) (lf 954858786567913518) (lf 516153) (lf 516153)) (node (lf 134705543946405) (lf 1022413882771505178) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 6789194542823244169252) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598021) (lf 3473785) (lf 598021) (lf 598021)) (node (lf 15637815465) (lf 1144016568389681180) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1144040757645852726) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 17181728988) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 1134993975837704199) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 9297969747952281223198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 9371981929517390020684) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 990883187016384526) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 483381) (lf 1144008871808253996) (lf 483381) (lf 483381)) (node (lf 139103053717709) (lf 1022431474018287628) (lf 139103053717709) (lf 139103053717709)) (node (lf 3219847) (lf 1153022669743390742) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 86867458637852) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 954862082686631988) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1022431475360464928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 1153025970023153712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 963886874261880860) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 8486430117691059191866) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 990876589812301836) (lf 17248919785) (lf 17248919785))) (node (node (lf 14027071633) (lf 1144008872278605868) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 9297996769550045495326) (lf 3557072917) (lf 3557072917)) (node (lf 134704738771093) (lf 9372081009808703979598) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 1153049057485979662) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 116557158760532) (lf 14564139161) (lf 14564139161)) (node (lf 8389042221) (lf 927836089292013612) (lf 8389042221) (lf 8389042221)) (node (lf 1810593) (lf 124809334865934) (lf 1810593) (lf 1810593)) (node (lf 3162383) (lf 990893083426488346) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1035922479140667420) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 927840487338524724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1022421580158320678) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490133) (lf 140752253812792) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 140752253911108) (lf 90119)) (node (lf 55528894341157) (lf 95661135872028) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 963869282344288308) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 1044959919260631078) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 86870344319004) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1135023662652096540) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 954865381624414266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886993) (lf 7969714092754625363980) (lf 17248886993) (lf 17248886993))) (node (node (lf 3422724115) (lf 95666437832750) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 918821193455861790) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 9371909876321398472788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554501334) (lf 5903651739295679725588) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 50029859659787) (lf 116556286296071) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341807) (lf 9371900847131911159852) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 1022401787740766228) (lf 1712289) (lf 1712289)) (node (lf 3195157) (lf 990910675612794906) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 954862082686615580) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 102262634922038) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 120958627897400) (lf 1859787) (lf 1859787))) (node (node (lf 42334217805837) (lf 116557158711324) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 1144039658134208540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 9298185936127558189114) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 5903624714399380570126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 98964972961844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 86869472395294) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 9298194958719975735382) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 1153022669609173012) (lf 2072701) (lf 2072701))) (node (node (lf 1946378261) (lf 1035953267681312868) (lf 1946378261) (lf 1946378261)) (node (lf 69823216672799) (lf 1026916379263418414) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 1022421579084578838) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 7969885240535582031904) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 138546787041308) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1026938369496236086) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 1044959921408114758) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044590043142) (lf 139646432673797) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 7895990176750040891422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 954875279242330188) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7305604285601620901902) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 954865384510095418) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840795) (lf 7600869300864496861228) (lf 3959840795) (lf 3959840795)) (node (lf 14564384981) (lf 1022398488668962828) (lf 14564384981) (lf 14564384981)) (node (lf 141304358887615) (lf 1153006177068728342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34636696838159) (lf 1144052852743716988) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228259873) (lf 9298122879135705120814) (lf 4228259873) (lf 4228259873)) (node (lf 9003074083391570215076) (lf 124809334964250) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 7231952430489609371686) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1026932871938015260) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 7822338323837052616762) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958063) (lf 990869992742436876) (lf 1958063) (lf 1958063))) (node (node (lf 3288604689) (lf 837764097616855084) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 86867458834462) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486623812) (lf 9371900865823608832078) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 7674674275065304383502) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825475609) (lf 1026932871938015237) (lf 3825475609) (lf 3825475609)) (node (lf 3959857181) (lf 837764096744439852) (lf 3959857181) (lf 3959857181)) (node (lf 2089167) (lf 1022398488803180558) (lf 2089167) (lf 2089167)) (node (lf 3547567) (lf 140752253534230) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 1144001175226662940) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042054213) (lf 1144013269854765108) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 140752723378208) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 1153040263674527792) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 1153040265822011472) (lf 548875)) (node (lf 88255274414894044227608580) (lf 954858784151683100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 1135006070466101300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 1022431476434206768) (lf 811083) (lf 811083))) (node (node (lf 2885902347) (lf 95666437472284) (lf 2885902347) (lf 2885902347)) (node (lf 792728653582860428) (lf 1035945568885194780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523106831) (lf 963872580879171642) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144976) (lf 1153011673955860492) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10134659219) (lf 1144009971924451374) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 927828392710619166) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 9298185950421209350228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872496543863466164280) (lf 1153006176934510612) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102815008776339) (lf 1026938371710943318) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309023) (lf 94566053789740) (lf 4228309023) (lf 4228309023)) (node (lf 17248788689) (lf 1022418280415428628) (lf 17248788689) (lf 17248788689)) (node (lf 3162391) (lf 990882088712699936) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 1035926877187244060) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352521) (lf 112156226453558) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 140752723574840) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112711552835723) (lf 117656804573212) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 138546787581980) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396576851988690042896) (lf 9371981919621785370682) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 5682272792713718054926) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 1135006071204577332) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639543) (lf 1026907584512950302) (lf 8120639543) (lf 8120639543)) (node (lf 16577650839) (lf 1135032458745249882) (lf 16577650839) (lf 16577650839)) (node (lf 1153060609606975724) (lf 1153030366190682132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214830093) (lf 1144039658604183652) (lf 2214830093) (lf 2214830093)) (node (lf 140200551866527) (lf 7822257252446690033710) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 124809334931478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 990906277968871456) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 954865381221548060) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 8053801014) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 1044959922079203408) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600770206283894702214) (lf 837756401035460638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 6862999530218191224862) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 8486466156383682871372) (lf 5839151123) (lf 5839151123)) (node (lf 8121131061) (lf 7010483402019495477262) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 102263641817146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 8412526040109193527340) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547387064394) (lf 1022407284762116108) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9445881521099734106302) (lf 7305631311597431685142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615255) (lf 810734797835190300) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825606689) (lf 9298185929530488422446) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 1022408385615937568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 1153025969352065062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 1144026463994478620) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 918836586618650682) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 990873291277369356) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 963864887183458348) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 7527109338470707314718) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 113257751461966) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 1153025967741452302) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 1135019265209892940) (lf 10805780631) (lf 10805780631)) (node (lf 434221) (lf 7822338316140471222316) (lf 434221) (lf 434221)) (node (lf 14430101663) (lf 1022407284896333838) (lf 14430101663) (lf 14430101663)) (node (lf 3227913) (lf 7305631313796454940698) (lf 3227913) (lf 3227913))) (node (node (lf 7010483411371519295630) (lf 837764092583575580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747289283) (lf 837768494790950964) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 1022431475628900388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211601) (lf 1153025970560024632) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 1035923578652311580) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1035926878395613236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 140749300326448) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 98965106622492) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 125351037190172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 9298122885732774887482) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153052362061512880) (lf 990893082486964236) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10403111059) (lf 927840488345157684) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 954849990474891294) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 1135023662652391508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496542763149099064) (lf 1153009475469443092) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 102265185853586) (lf 117656670634070) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341855) (lf 9371981911925203976236) (lf 8523341855) (lf 8523341855)) (node (lf 14564335777) (lf 124809334915092) (lf 14564335777) (lf 14564335777)) (node (lf 3293463) (lf 1153018272367902752) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 102258474139676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 1026933971449659446) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1044959920871243838) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 125353386082332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 7822194193255813709854) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 7822347340931912024140) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 7231799294908138962958) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 116557158711350) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 9371981904228622581790) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882133) (lf 1144052852273938522) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 140752253517844) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454287) (lf 1144040757645852677) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044446) (lf 9298086850338686091310) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644005) (lf 1022405086678351898) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 1044956070567280672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 1035930175722176540) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1135032458745249846) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 140751984681048) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 86867458637829) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 7896017198347805163550) (lf 11879702673) (lf 11879702673)) (node (lf 14295916739) (lf 1135019264605634636) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 990879888481452046) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1135009369605242938) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 954857684640120876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 1022418279878557708) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 1153018271696814102) (lf 2105597) (lf 2105597))) (node (node (lf 105014166282391) (lf 927828389891653660) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1022421579755667488) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293509) (lf 990893084902883376) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 113257751363612) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 7896134307331279798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248936145) (lf 5903651734897633214476) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879456909) (lf 94566926450732) (lf 11879456909) (lf 11879456909)) (node (lf 3825639461) (lf 8412553054010376405022) (lf 3825639461) (lf 3825639461)) (node (lf 121510599237781) (lf 9298194954321929224270) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 990910674807488526) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 113258624122958) (lf 12416393365) (lf 12416393365)) (node (lf 1024045) (lf 7822347323339725979692) (lf 1024045) (lf 1024045)) (node (lf 1810649) (lf 1022425976594284558) (lf 1810649) (lf 1810649)) (node (lf 3195149) (lf 1153009475872096282) (lf 3195149) (lf 3195149))) (node (node (lf 88521290481808) (lf 963864884028997660) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840344261) (lf 918833286070501428) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 140752723410980) (lf 15638257865) (lf 15638257865)) (node (lf 3375445) (lf 990906279579484216) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 98959670804508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 927843783054671926) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 1022421581366280248) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 102263641554972) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 139646433181724) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893198023) (lf 102262635184186) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1153040261258608652) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1026919680013271092) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 963857189729648670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 1135024762163773526) (lf 16577667287) (lf 16577667287)) (node (lf 1007675) (lf 7231952420594004721684) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236565) (lf 8926462042) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 810743598491795502) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 1153022670414479392) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 117653515976732) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 116556286296118) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 140752723673156) (lf 1941733) (lf 1941733))) (node (node (lf 43433863553039) (lf 138546786828293) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904783) (lf 9297933719155262193694) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 7896161338824648720460) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 5903651735997144842254) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 138547391594550) (lf 1237015) (lf 1237015)) (node (lf 12416516248) (lf 7895990184446622285868) (lf 12416516248) (lf 12416516248)) (node (lf 12691760790363645214744) (lf 1144040757646000230) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884832075838) (lf 7231817313704694988822) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636831121423) (lf 138546787581957) (lf 34636831121423) (lf 34636831121423)) (node (lf 516145) (lf 9298113871936450363438) (lf 516145) (lf 516145)) (node (lf 9003074085041039229124) (lf 1022418280818081818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 1153018272636338212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 204817) (lf 3506553) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 927853678659469340) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 138546787582006) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 17181925596) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 1144001175226662917) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 9371756724247253647390) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 1135019264605880396) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16980549845) (lf 1153012773601722382) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893719) (lf 927853682350473292) (lf 5972893719) (lf 5972893719)) (node (lf 483373) (lf 7822257251347178405932) (lf 483373) (lf 483373)) (node (lf 138553297895628) (lf 1022435872064864268) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326211) (lf 990896381692985366) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 1026907583170199580) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 963869282075590708) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1022435873407041568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 990899681972748336) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 3288702989) (lf 116554273030172) (lf 3288702989) (lf 3288702989)) (node (lf 130306960629901) (lf 927843785873408058) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709681) (lf 1153006176397639692) (lf 15906709681) (lf 15906709681))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 9371783745845017919518) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 963886874530332756) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1026937269984591877) (lf 1269787) (lf 1269787)) (node (lf 8389042205) (lf 9298086849239174463532) (lf 8389042205) (lf 8389042205)) (node (lf 1777873) (lf 1044959917650018318) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 990896381961420826) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 94566053412892) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 9298086853637220974644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909421) (lf 1022425978204897318) (lf 909421) (lf 909421)) (node (lf 3359063) (lf 1153049060304551992) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p27530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x423e07880ce864b05041924be3880e17321acc08f18320d640bf8c0d173f1da4847492ba0fe303239fc6b105e214141f7803086b3023c60c873f173e09c438d87251256249c1ab835907061b0417882f317c621cc606907f17f2427c333862e811f1cfc5cf82710e4a24ac49390a315b60eac1ab8353031e06440f186c105e200c432086670c5e0b2c22b808ea1470e5c38d90a3216a205c3b08877216542d638d90c8a1471cfc5cf86670c8209c438d87250e661cd485a86ad0d6221dc31783590ec2112485150c9a19e3032856c25b0681420605383e908cd41c625b84a6907f1144240473f981a433456d90710cba1c6c39f88770ec220fc8408c18907f42b4838865d0e361cfc43b8761107e205c60690cd15b61c9486890171806132c86450d18c621934327864717f22d44609844d04c6167c30a50ada0e2197438d873f10ee1d8440b8c0d219a2b6c8568c19219f43242658c030aba0cee5fc833b146142b6838865d0e361cfc43b8761181a433456d9081a10242b2866d0710cba1c6c5f186f90e8221dc3b088170ad215945fe8c0d1812113c266854e8f37218c3cd50cb8ee2019a047c08f17f943268408550a18f133428b50c58c861a3a861c6b706a5210e4218614a1831c6437b873c90d31d84434507f8e3a113431c907ea17f09c431750bd90ea205285dc7572173428460c508f8e3a154c2a8860b211d42b638e881710d242b285bc71b0e7d42d63a88c1b072e42ce4398be2a163196c39f48738df21cf23b4c71910e621dc3b4876110ce205c856c5530aa2180c34e8728a157045c0aa509d89ae136401850938e520ddc3688b5120e6304a39dc65d0e361be41d2873aa1231994317445988b2115c01850758e361ca4833906d8e361bd432a873a8ba316842e84c178e4a0d62492c451210520763a8874e8ecb0eb43a7476384a609342e0475d8b4a16a411942a78c2a0a9c41f886b0f7508b625e845a821b1914827875d0521023e6068725045a24ac047810d16a209b48398645209e0c5431782910b4a16a43aec2d304650436227865b0e361c94116810d215a3064320862f0b4a1b0460b83590dea05fc84e410d8cb60432196c765103904361308271173e088c8448395059e41b2047cc0d0cb618b4047820120ea1ce443b8761102e113c38d87252121023e8558bf90e36113c849865b0446154c2a787d1021a1a7c35186a509a2133443b88790ec21d8c41f87c3065a2d4431e808f0c290cb60bf862d0c3a1c94495904f06ae42c4118408f811e24a4492826500261d6c3ae879117c628c41c88183064a0c7c1968144a1630eac8408adaa15f18e485450938cb6424a855c62d1256249c855909ea127424c40b50ad8c7642a2855c2f3089e196c38d8725211221dc3b08817212342441ac50a98e36429c39488670ed2205443987d0a14f113c32d871b0d361a7439c902f0a9d42964358816a147205c8488c0ca1430de4518509f88aa114c018509d8aa6426e39c902fa05e205a84cc02d0329425e362909581420f7c08f8030a12740bc844509182fe154a419c83310f1423e34f8738a11b169c2d48030a1171bdc39c47e7908e1f9a844d0750e71421e2ad864d0e651f963f28466a10b063c0c88030a10719448265081830628c283fc8770ec2205c439876910ce1ca434e854ea0fb1c6c39d507b84e20b22839c5a30c964132838c3a517c5419e8338872a0df0e445f1422f8e36098c838422da0f608b4495829b0cc208e2116c66318361c6c839822d173e2f8c1c6822f182e1bf432986250c2e088c8278b5104c641ba419c85b106541ce839907b8cce2e7a83cc4070ba141de41a8847100941d637c8be2a0e741cc3308c16a0e70a6c49585c9046d41c61ca906f859e1d04836d063054d1ce638d8738a0d7156436f872c8fcb205443a87e4a0d32054833c87510cd419638d874120c60aaa3dec8470f79418e3de884710f5418606a80d3004a01e40a7505f846219b411a4771908a1dc282ec3d5082d0c5601f824d03f60872185c30b0d620c5282dc051049e0ad411850598f0e415e43287a28227045408986c49f5b0bac1a94fa78a36147c3624fa59f4a3e9c2118fac9f4b10942178fa4a0ab00f40bb8084a0a7175c21d90468bb316942ec862ea0a307ec10d504f849e0934148449f893e0f6c20a5015a02a413c20d841909320f54240504f886a10dc2405015893e4052826c72504da18ba825c66b08a218ba000c00f000213941f5504780a2411a824c111026d411e11a802f0831411629585250d89410e0bd81f6a0831c941db503f8b4a1c8c38086c4816300ec05847ad90ca1eb281dc051207540f6126805103f608d281dc23500320212003c00f000e000403384090ed61f6e43187da873b0e7481cc0c1039540de136829705220d6404980f7016540d639086470dba1cba819c71b0df20e9c3a05031888a02123e5c84d10b61f2a817c76110ed408e2cf86d90c6e408a816c2eb062516fe2d185be8fa31c6c32d844f0e721a7c2a7433b83060cea3b3c7670fa140ae0c4834aa05305040e45027842e40962d183f90b8d1f2643587c8a047081c2d950218e36205440b87690ec2219c43b87290bfe1ce219dc44d0aa50ce619d807f0671407e1788234a03b1b3c1998710a0371c74265854ea03321d443950178dbe1cd280ac3db0839) (q (ReplayFast.packedGroup 6 0x419242cc3a320c5214e37d8be290a31c8c844422f8cba08ba427c0532029212638f902a908f1c948724845808e415a119c0510465210e38d90ee908305c419b483b809e418240ec723103920be38d8872800310ac00045af8b3e16ba093c035024d17362d085cc841b00dc106420b806e082a104c03704110fae01c83ea815300cc05440ab806602aa0a3c047028d051602381448293011c0a44143808e050a095c0350255030e02280c2818b011406240c7808a031a115c049045508a60248228825b00d409643ed80720fb2107c037041d04a601a81288817012c205440d80961032204c04b0811103e025840e8e7b1c6c39e482790d6209a3b9c8750ee5208e43a882e8fff21d43ff47bf90ea1efa3dbc8450f6d1ebe42287ae8ef721143bd47f3908a20ea3c0c8450f011f8642287f28fbf21143f047d590a61f523c4c8530f111f4e42987de8f8f1f4c3e3479f8fa61e7a403c823100d1ff641187fc8fd3208c3f4483d908e210a414c85b10b11fe642d87f88fb3216c41447cf8f9e1f62409c7cf10251fd63e787f48fc71f3c3f14821904220f23d8c8210f611d6e432875a8eb3218c3ac47b390c61eca353c8510d4d1dd642786a68ee72124353461590821852033c77500cd1db63b980668ed71db4033475f8ed6019a009c75f00251d6e3ad8012902f21dc43588170aa942c638d90b086971c7c1a547298e321ca22a9c71d0aa5153e38e854e8aa31c742a845558e3a15522d8c59f0b6116ce2cf85b2a20b013488451018b4e44027e5c7231f95423e026908ea1bf169486f50fb8c8643ea87bc64321ed41e61349078a0bf014482f50178e42405a3b1c5a30ec54176029905ca157013c85550878e42421a829c65b21153eb63928fac893f014c24f5051849a4142824c25320a5407e01e904884630144118423580a208d211cc051047110660298418883b014c20e441780a6105a20ac0530829106e029841a8e9f1c8c3a7423780a208da10dc03f04353a3e028901e86b71c941ad47318e421cc205bc03b016d02ce01d80b2840716a410143e18b4e0f8209dc03d027504e601e8138826f00f409b40d1809a034206ac04d01a9178e2d285e2829f013c0a74151809e05420aac04f02a9054e027815281a7013406940cd809a0332067c04d019d02d601d80b4817300ec05c414d809e053209ec03d027917062d185c08b8b168c2e245e18b4a17822efc5a50bbd17762d285dc843300fc10c4221807e088210ec03f0439087e01f821e87fb01041fe43fb80820fea200c04108010ffe02083fe8807010420143538e4a0d4a1aac72506a90d5e39283568b87168c2e145c78b46171a39ac7210e691cce39087328e5f1c84397472d8e421cb224bc04d092d1d7638c910485271914149427f80a21d7213dc27f04f63a3a3acc7590025437621190dca233033404d809d0c5d445e03381270f0e1db288ac4190b4e0f7436251139ce63c040d28f38a22318a413a82730d8a136e26d84dd0061443e314862701464232886c02d004a116a885c3df08b6009426f449781e6125c884c09d019d441e0268051058d418e32e80c12066418c15651058e3a1c6c69b4fcf9dde0a7c7e7510389aa142a880c439087e0f827a6c19f035639f2768ced11e9a07047b650ff9eea3d4c0e08ed6a1fb007400f8194a1f7199425b8694a1f3406441245cf8b42196437e82270b9d43de01d8041097a122a7ddc44f203520e61c682e10652167c32c86fd044e3eec18f85e50f8e173c3e98838a1eb3c5c74581a51eed43ce33284b90d2943c63308690a1df13342a847eb908e1faa876d06f21d50a4e01d803f05a609a414950eb85c20ca418f50e98c4a1a523e5c7cb0d4d1ee643a87b8a1cf08f470350d7a1ae019a872c2b305720d6a056c06721ae02b2871c66509721a3a870c12511813f2e331874e9f8f00ec01f86910c4a0a4a7ddc03f00823eec7e585ad1f8d437e33085de9057211c415476f90a61dbc03347a98fea07d43e787a8a1bb12c4849d09300cd1eb603387ad0411436e414885b10d908ce15a8232a19f202c3c7c8630f1d212e435884b0d4d1e4e0fa90cf0f254366406878790ca1e1a86bd0cd0ed9415e0818144a0831c8c8204777a0ae1dda86ac4c501091f0e42d87c296a70dc41ba8b52909b216c42686a6901f214c40750d38f421df6431877ca1a3203c867c8530f491d0637a8655094e10143a088330b9941de37d851520ee1732866c8650eed432607d80848f5b1eb43b650c38a8a1dc60338771102142d603384b32127424c3b750b3901e424e42987f0936326bc4d88084833305f40424197833200940cb507985a641ae33382c88a1f406c36986030e51141e28386af0a1d205617982f1213d1d96391866f0ec9186e39187010cd21d3a1b5c71f073621ca192c6ff06490cee390906a811f41e4606871d06d62fbc0478c1b217618c430f861d0c36185c84483af15b6424c4338875102a190c19d5089a1861d3a401c85b100541e63208c188fdb208c3f647cd8fa61f32837c7c5106b211c41a492b859e0aa21b5c6450c822d441b58c188ec31c9439786b106a50d662d09078811f023c40b876110ee1c6c83790b2811f1c6c04790890c16196c5fe8c0d0a9e1a7c266873d18120e5c2b78ada811f0d645fc808f12563062851c6f50caa1ce21acc64306b1) (ReplayFast.packedGroup 6 0x18ba3d4c0e90f5212b294dc2f104e6305a94cc17502714a5e3d887d6a52b172c115529381d21e943f881f5095a06cc246926aa52305c4128833c8f671e3c3d98143045206cc14d80cca51f0384019804702061dac3c39288a51b187c3168486a51700ac013819a800300040555289835604a2943c105033e04a22dac4410c8616d2942c63f0bf94a0e2c6858b0d291e663f18798a5030e541c3838d185549fe32891f2a4fb05f419f44f9884e1dba23cc61d0c5a0a42235c46b08f218ba122c245006e011c0ae90ca89db13b427c86c48b6b16d41fe411d823a1b1293dc10302510c2612c802b02260c242dbc5b7043949e61268230a4ef049c00580a8a4eb148c0a85273822204e2938c093016549be04f8194a45f049c9178144a4db13dc09c526b812203b4067526984aa0872933c257043549962dc840290bf0ed406583b6900f201c42f5263899a132468552618dce4274285525f8bfe41f292ec77310a9496e86d85aea4b302340625257885e393a92ac1770625494e7218e030b963952928c08101060cfa925c07b2495493e03d8079068149360b8833ea49701e419f524981020cfa815c4352055491e37a906d106249164148878841307e410452438512086a920cd9905fa37d291fc35d06de0dc44f74859844e216291ec2eb182e424c1aa523784da48dc903523b82f204f291cc26d06ad48de3588c16a46b03d405c523382de054a918c0ef01a548be3c38790a45b024c0ca522b81320652767c1c11d9d48a637082eb0e5e187c60b5215871e4852913c247219548961d682710eca1adc1ad51d989924762911c35506ae1adc312874ea3df18d48f752218ef61e2a90fc27106b50f761ee84dea43b1134233521b824a13aa90cc6ed0e79485e08f84df0052065290ac1410dfe484284bc3ad212d482e1e58320a037143c9058877065a42dc305901aa427045c0a752118652483e1708320a41b0e4c13182a8a41721f443890b70e7a17fc34d8728a413065c7bb52078c9e1cba902c6ed23c5480e37386c48d43207c19687cd10fa1a82209c66b0e0a104c2ee5201874e20ba8ffc2e1109947f61d4873c8d430e8485b873d0c1a1a841a551fb875247e632e90b6a3ef1b8439751f584d20a528f9c2690c5d47c62658550a3df0fa42d951ed842e0c4a8f5c44f0cbe124a8f4c32f0e21479e8178552a3cb1164317513f8dca44fa8f1c72920ce1cf28f0d111182d477e37285bea3bb183c2a751db812200c2819c65b206547660a085178a6e145a8ebc53709cd47560a084070a31474e0b6814ca3a30bac60b45c1842e17028e7c6f910320cb4426887d0c0e40ca837d06f063d47361758354a3970bc411851c98ed21cf281bc65f206d471e13a8356a38b17942ef50278dc6409a8e1c8290e210aa6060865f055147063b98866a2e345c428b51bf8446178a8dec6c9225546ee0a090c6a373113c060865f092146de0b98152a36b1e7c40f423784a208da8d9c6a90d621d3c3128352a12f19bc13888508e8f01f41fe47458e8e1d1484b904ca3631b8c1fe51af89aa14228d6d0690aa546ae0bd833ea3530fbc28251a785d60c3a8d2c16f02994576264915ca347085c32585c6a343180c394519f8992139a8cec26d06a5466e17586c4a12709c41dd44af8862092c84984aea3330cb443e873ca30b1bb48c251978c661b443945195813603528c9c26d1f594646139918f84ea42728c6c0950161462e3769182a3130844148517f899645fa8c3c39721610f661ec83faa30b1b24810d0210a9e180c305872920ce1ce28bfc6d30a1e40842a7887722fd460e1cb873ca30340642a7917f8c161ce23fdc3e90c6a1b5c26484e70ff61fdc41587ff0b5e14548bec5e5080a17728bdc0c11ddd45e629a870c8ffb1ff44385177844610142f1517587aa10528b9c1b50a2d45c640386a6a2ab1b2437891490a6e406c202881922aa17728b7c6cb099a14dc86e512f8ab644ba8b6c6690e0210e422385dca2d7213440c854ea2d313542825167836a3d827d8cfb11f56123c76c516584a608c28b1d0a50a9d458643b915fa14a3eea8aec5370a29456e32386dd0e59456636585aea2af1fb44294823904621528aac8290bca1c328a9cfb51f56144c7aa43f78c920fdc2df515184e20b2a8a7c327061944ce3239132a1bb0fa486e514d813203328a5c117106f05c40a648318d96179c38747ed889e13344188837214a1fb440385550926070428c5149899a14dc80d8515228f200c40c514582ee04da8a1c27106a5450604c80d4a0cb18d483250dda1ba2f8a89fc217061944f643b90a517c544ee2ab859c8a1f4294434850ea273051c89bc78f0ebd44d637185bea2671b742df51318aae0fe426a85470dc61412897c64d0e5944b604c80cea25718e439451298c921b8c1fc85bea24f07cc7da51258d92448e31c9119224341a4394511f81e6034a88ec7eb1035446e326855d0e5944662669109889a153a877ced9037a3af2872c44f0a9d437627390898ff2206283bc183089a154a832c3e90b5d418e133834aa0c3200c28a505781e2034a81bc263107940ae1ea8418a02b14dc3864be3889a406a3a0c71b0e811cfe179873e90eb07940ca487380964372056c033015921ae392903690cb013488c422d892a08b2431c5a120ed143e38c850e821b0144086485b8cba))) (q (q (ReplayFast.packedGroup 6 0x12c77980491dbe04ac11a802b02e63be481e8edb0012075c37192911dd60bfc77e843b0bf90bfe37189210e163bc4494850305f63ab20b9c17324e904ae0248edf207a3b6c0258ef3010601fc0958ef90a46106401681508257012476f82511dd6094c77e807f00121c2c49482fb1d5a015e08781368013012c779852d00923b7c0258ef300120bfc0b88173208e3bac77c85d70e163bf2004c1d705ea1384004805705fe04d42088ead101a1e1c09542ff85fe075c37380491dbe012c7798d831b0214c2208c1d709c2015c02d81730a8a3be21eec1d709c2012c779805700b6144429185411df10bfe17f804b1de610e421a808103ae1b9c28584d509b2054217fc08103ae1b9c0258ef31b06360408783dd1dd60bfc20843dd83ae012c77984390106020403e86e707b91e363c688130a7d248638585ad135516f61ea83fe83af012c779852d00923b7c0258ef320923bf44908ef903ae0204041843502a23bc40878ead09ca261c385833f1dd5075e4908ef900963bcc0248edf20923bf40eb815102aa05b40b88ead1dd61c2c4c384e51de215a48ba41d783ae00b40878ead0b7a1b941ff8ef109ca261c4c1870b0b5a3bac1828eda8b7b075c0248edf25223bac38589871252139417d8ef11db616f41ff492180963bcc0b984390a99221617d85ad1241075e0248edf00963bcc6c18d8103ae05cc29184390a630544016811b0bb610621eec0491dbe012c7798d831b020f7411a802b04021046294815087bb3be40248edf00963bcc0278d831b02175c2ed8efd02361c2c0a88885082202120ebc3dd1db205bc77c80491dbe012c779804f1b0636044c885d70bb63bf408d8151029a10440eb8eef0a6246ac77583c30e163b8c44290c89323012476f804b1de6360c6c08991005a00ac08c82350a52020c20c499182de012476f804b1de6360c6c08151029a14a40eb82011dde08d4298c24f04a23b8c1e18eea87bb012476f804b1de6360c6c092b10a5226442ed811b07ba1b12294c5290a621b12958c0491dbe4ac410092c5249a3baa962c3cf078a3b8c82d8eeea563093c1288ee3079e3baa954c787024d264677c80491dbe012c779902b1de240f48248edb0b8a3bf42d68983132214dc4d55047810201fc82352a184a208d2901c10f02da05428e1c16d02e23ab417d8eeaa2371b7c88d51bf81ee02c28abc2f104e60d4a50bc5e322ca177250ac5c704b216fa509c651052d283607b80ff0909282e077914c8cf71a1433d862e940f05fc502c4cd0aa927a61c8882f065e27368e188788f9f4a8442a42e790460b9c3e782eb06ee27a41368fad1123305c0f283ba911b18cc2f3914e8d2f169438286968f9f2814171837314350b9e173856314211efe32091f68d2f135490142e785ce273434b92c48d332154388469785ce27342b48a0d1426113c266869702fe1554196887d20a51a5e1718a1b0d2e09b496a4697982e0bac9694653899a4b622ffc6990c2e1a5a173c2e314364ac450984cd05ce4b7c50e42e7a5620b8c50d91231416190c17392dd0bca1c6428887250cc6159c5068a07089e1bfc0a0838f22ae285c2d287010bea17dc50c8a15065e18cc387885d10aa4aa43df849f237e0c8a173d2dd0bca0b8c50d87192562224444685ff0c16181c3298a13099a448c9728567141a281c32b86ff0282285c38085f51432285419791550e1e217442b88551056429442587ff0b5e155417382e90a3210841e983eb030e1f3c00952e5a56217fc50e86f725c70e5c8f152dd85c6286c95892dd141a159c5098a1d25c3133496fc6f720414b761718a1b03661444958848d142615d489187550cc6282c96dc643097a1a3a954c8350bca214c50b86610c5e098441e85f52551214e2d08852a5b31ca483490e4a2af16842b3856b141a27342039156a5af05c40a952d586ee27a2969c373140915762ae9016a097169482552d183123d1a965c3e30b5d40963719024a57f1d4439752b7872241f2507c25505b9208e1718a1a8e571c3441185cc85c71d5c96782e314124b1c36e8a150dbe283c8438a0b07d218d450c92bf0b3e1b8450286b125621cac509871d09964b2c2d98825256e1dca965c88f040a081c43589e885c74b3c96386e1140a0b8c38f86dd142a1b7c507908714160fa431a8a19257e167c958872b1426132c2268773104a4b2c2d752cf8c821cca963c757258d4b3638285dca5971794958859f0c6a0fa42f38775142e1f9c33092c988ca12a434752c78c821cba962c56b14394b0e2fa92c18cc21a3a95fc6f10dda28442b18a1ca57b491483e482d9056206a3f4c4670fd220b2110c25904414aee2208402a5730b843b952b785c2281a958d2b1256d4ace22083fca5634ac450d86470eae0cec9598a0ea56f28543658a18a56b1d4439652b38d9a2862958c6c914314abe1c88a06a55b05c4955c25f067d4aa62cf8a14a31f1b0c94d918f182d20fe25a883ea04f1944813514f90f621e441588290b621c3c102914ea54f0bac95351d590064752953d02d061a05dc09c52a5842e192c14848278e1e209c42b52a3a03241f2950d0190e71170632585c08237046c08c86c4a53f024407680b1016649ac066927f88a219c493f529d8022002c24780c508121f8c3c1448b81de07440fb4483820604aa23fc48b0c3a120a238c47f08e2) (ReplayFast.packedGroup 6 0x490a422c159108908ce1278232903b198c40e4a0985ce28229cec7570e614c960489324a73705d49394009808a00222dec4350b79470e07691c289eb10fc27a51a38dca468a2aec64d0ab945d621a9174a0bb10d482e5051807e41429ccc701142d4dfe177937ea3eb0cbc387478d82ca1e322fdc2d323e90fde2fd83f6a72f40bc83e53958182197c1d4907d10f61ef43f582ad0c26124a0ccc25b03314e4e12a8218a6a34a6c60b827104614a5e42587c1063d0c1e0bb813d060e044a2e2c0f901710fb637185c4841710b42d680b30162117413b83ed252e082a281c44126a113ce27985030d894e460f4911ea3bf08648ef821a8417090c2d681f904154e3e079849d225b078c8965265888249929c6c5b9043905ae0b5876ea7171914349535f82d64d7a9c4c0f726c94e1e078914ca70b03e423b9270a62f06dc98b503184ba40c29c1c0a1013e18ba9c0c0a108b54d6e07c935a8ec71d8c11a537f85da00c29bec02f043549e60fd9278a6f7199422886430c5d4de631c844d08c9466e392919aa6ef0af49bac0f110c94dce2258464a6e310dc20b536f82ea07da9b6c567187504ae323812aa6c74d8c240536b8b4e168c1ff536981de44b29b3c0f526cb024c05853638ca202c423f4863880e179c431527b82b249ea08fd0cb1022150a08ec11f0239409604493628c931924812536381b202aa9b0c2870c5d4bde03f807b03ed1e6e23580b28eef1ddc0554439887202123afc08d265906360d0808b006603a40ad81b5008e1d7c3b5879b219a06341af92f6901b07a4406535f8e1615129aec4330a7d4d6e23a80b2a6b306cc0fb5357a1961e9c0fa52eb81f24baa9aac19f036a07d217dc7f109650a660be82fa851f0a3c30f8298a4c3009400f8017005649829a9c5130a7d4d462dc85fca69f18fc2df534d88820ffa9a5c43b08314d2623d80b2a68f05f4223854ca55303d405947dda5521f729a2c0e508c202aa9a1c08b01551e4e0ad81b50f2605129a0c25f01094cfe04480d901894cf608d814ea677078c94f5339812203b40595337a4d60eac8e15335821e0542936c11124d913e602584f8a667005400e80848227044c09c5277a19a49da998c25f0bf94a1e0b09286812b025404b862ea65f16e41fe532d891e0312995c1c124b14bfe01a92fea65300d40b2842f25fd4c9e1e985cb081507860f0914c8fe719143f947318ab21b7c398532581da02c2991c03b01ea0212990c63f21c50af615982bd0c5d484e0ef9212a1a307d4868853ea44f00dc0af80470866489a3c6c78d025149b60bc926ca63f01e403e854ca63b1f7c865800508114c6e0fa905902514c6621a84a322e940c607f9030a62f023406153158dc21b7410e5313835e068c6a5531185220a5c07b80b2a61f18a42d185a9260a02cc03d80f7043a0a42986c5131b61210612d8840a6170f2c1e08e1ea613026484653058c524c12978d2f11bd60bf46c7530781b635e2982c29724d20a52873cd8902ca377a6fac1590206050a6f4cde921ce37d2981c2fd04114c060b481611b294bfe865878b02514bf6076809101994bee0d78d56a5f300fc01d8296a5eb18a436085a30b521ab414a829103ae4bd297bc0e1011602a2705c3cb079a382a934c5a30b5249a297ac30f04394bce0b6810f02714bc617c82f71b154bbe6ea83c91ba14bb62d285a304be49242fe52eb88ee02ca92ac33924aa0cfa6f4c247048637a23d6c1f90f594ba60d681a31b0d4b9e32786ad25cb1d5c39752df81c203a46ae52778f0e49da96eca690bce299a96ac177067d4b4e280847b08014b1600e806901654ac618183dca523096c19f5275808a35c28e1c09101a143b68278234a193432470a823f1c0d432612482431bf117c621c85f09b0b36442898d84998f02040418340998b12ac02c4cc3998e33142f38cc2a08f051477ed0cf0a7d396640885449c33068470c405782da015a70cc0e1011606d405487778eee07d21eec5a30b520f726ecc0250165360e2d68dd89323056c0a249878096011c6d449838d661afc2d285a70a66126420b49299ca61c2c71449219cc239643858e2e910b16942d48234904338fc2728e58901b127493547f385b61a5227ac5a30b4e13d41ff477190421db22f8c5a50b4e147420c45db8dfa0e342e7822721d9175e44a8897010911ce23985c9887a0ff22e0c2d904be1a422a0c3191b3d14c66068329189d075e01e81d68a5305dc09e45239ac206ac6cb44ed9c560f3c70a44119bc238a41e78e1287bb095c10e431582c2090c94742ff9bce38bc1e78e1885f7097c19b41d78222024c846417389ee48ea095c6dd0e69016e37285c08013011c0048ebc80b31dc429f40099b02360c0248edf00963bcc09585db03ae046c00481731df1002617d85ab0012012476f92911dd636046c1804b1de604ac2ed81d70236175c77e85c900b6016438585f10fe620441ee841102a10bee00480491dbe4a447758d811b06012c779812b0bb6075c08d85d71dfa0c5476d82ff1df21c2c49491c305f604dc75642ff80923b7c6c08d8300963bcc09585db03ae046c0b941d780963bcc0248edf0256175c77e85db0012075c6c18d810d621b8c94883151dd63b6c17f8ef909da13f477888851d5904ae0248edf00963bcc6c18d81025608d401582010a4614a482381508a47)) (q (ReplayFast.packedGroup 6 0x4e8e33393a2a8cf093c16e54658a6e3c8aa31c7230cde42faa30c537224d517e0f981831eed51762f290dea8b707cc0c08f76a8b317d434954578c8612d2a2aceed1ebe06ec7d05453896e1144242545183124fe2a27d137028950969c19424a89b437495c8854a8930eb48a152b98de64ae292ec71f05ca1bcc92e90dca87f19a42ee51f38c9e4b9c8f951e9808200fc2e350dd8de647a2825c4cb21b9184626486108a2f132428b4305860a0d8c825543d8a6e4054a1f84e68e131fe436987190b3e41941f4884d0e12139a825c755060a412ca1e54478cce0eeaa1ec379153d412e3aa830520960de452e504ba0960c143aa943986e60de451a5073a64a129a825c3050eaa51241bc9439287a2ac40bf8a4904da1c9426586430da60cbca238555280e180c2248a7b0e521994825886d20e62ab44148831154d511e40c832d105221c48fa91970bca511aa25c095016d506643390bd27f2132c43687f910de1f9ca0c921ca8930c143aa86d306f250e454f8a6f02fe18e489093f8a88f016c55354458312060454f544383e640a23bbc1b50eed51060d28e88a6e70fa49b9543f8bca0f8c2df543d86ee0de4501543b82fe501aa1cc37306ee0de451a8a0328122972a1bc65f10791ede02880530bc508a611487b70f2950d619793e085530e4c154543383e62a6aa18c17f2811434e86981f48eef022c07081a10eed416682c81f4a85f01e46ec43058eae0c121fbc6e507ed50ae31b85ae8b9b1bbc2e643058eaa0c14a158361156550b6330938aa8571d5c65a50158d9a40529f0c6cd27c1475e26491d6a8271b34a095429804a04e2a13c1d303ed40563789014a84b04740cd5423830a2caaa0cc1a509d5471611191c48c2b1f6430a54138b421bbc9ea420385da080a3e6c6690e02177a308c53709d10d2e38f8819103e21343e6861106954fee0f98aae8fdb101c3f68852a6630d8454e420384d6080a97ac61d0c5a0a5a952c18103122a728f6c36106be280228bc6f10a2d12d625a8451090d3fe637291ec860b1d5c3aa9421060a4f9ca0c4f7da3ea318a182c7570eaa506418282d328250c163aa875715660c14237c37118390c163aa87571a6e1d543ab8b3b156607cc6a18183060a11bc631832f1efa164c7b4446f860a1d543ab8ab3167607cca0c866704e2350c4e4872506ea2e6c6318645275e4a941978295042a4fec04992f508e206549d18f9d022211bc2cc8ff2860b1d543ab82eb283209c460b8ab30cce09c439283751736492c32293af254a0a5410a830524e20cfc25e808127163fe499851ff8de647faa0cc7550eae5064a10cc1d283f0dc4559541d8e0a437aa0cd4190eaa1d5c5599409282d50663aa875715665064a0b541b80fe01e416e5419a32607943aa83baa82f0dd45cd503983e640e29fdcd3d02fe338431a93fb1a6d505629b8d2aa8272e6c1ba8ab2a82318f441e540f84b60b72a06c17724e5502e1b88adca81309b48e854078996113c2aa53d3a7a630641948c5ea7a70cbc9e95405a08601ec8d5540386ea2afaa00c27106ad4ffe1ba8b9088fb11bc23e862ea43f0eb490f53fd812612129fdc205042e34f49f7c6d707d24fbc9fcc4cb27e94fde7be8f9d03423a5a9fac44d0aa94fce04a80b29fa73f4c1e68f98a7e34c440498296a7df20b42d953ed81ee02e21ebc3d708014f969f293eb86ea0dc45aa5099805242629f4c3d707f54f9e1d593c0a7cb28d41b78a02a7c701f404081f6a7c31bc429b8710a7bb3df47ce819f1e49306e9ee8c1b065231829efc0fb03ed3fe62d2866d209618bc2ba80a10e0a04740ca4ff39ff23c942728ff2a7bb0ccc1978be689bf132c2aa43df87be137a847c2c5211e0b2a9edc2f1273e0d6a9eccacb071a2bb29ebd3d7071a0e3c56453d795d60e4c5d553d58e3a132c42553d386662f929e8c33f062128562e38a150431174641a85d0a1830e5c86053cf84e20eac1ad53cd872e42da9e5d08b099a458e8b18876a793024c05b526785d64f24088902d24ce0c3a9e4c2eb254e086c03f825702720c3a9e3c0a103294f163228694a7871ef43e2518984d64622610cc2107160e146214c21991a0e4461053c184e23eb29dfceeb25ae3af204dd14101aa026c60b53bd821e053a9ddd2d702a605b418753b98c661b442d851f58de647d29dbc03f00ea00f4039833f061546b622691ad232d4ed692a830c8407084410153b3898a49c29d8c183173d4ebe32293ad84da0a429d5d39f25354ea61b893a786de27d2837c22720de4e962f385cea74709a4322862ea74310ec20a539f804e00ac0ca50d58c9e09b43b044c3898643529ccc32b0de61c3a8f0c72523c11d062d087408e7f1b0c39f531b82c24c6a97ac61925e94c76025931c93d31bb44f451498de245228e7c71b239d44463929110a22b014c88a519f8da6467a3c9c1090f250636084818ca6ab056c9aa530f8c324c3a94ec0df25394a3e0ad928ea3a7043c8e951d98dfe476286ec6d721b94d7e3349398a65b10cc9af475f81be1d7a993c0df265910b62169326a60708f49814e1982b638622e0c6450b814a260b09288a52b090c94a48318dde20c2281c2590a054e4624e9390a71b09649c645b784b216da930c13324c14cde0769336a65f11049974209847a0822982c6192609214e32b8852a58718fc961524384aa) (ReplayFast.packedGroup 6 0x8c2a7dc7eb092553e61cb8a5c8f5b08f43d654f78112030aa7ac0492195507e07893750cca034a9f7c43f008201340788198982b3f9c78e84e51fc130460ba901e97f70f1c7f74b558c8612f434946a78d4e2d541b9941e96ab1a9ca1c8c1c8d4f1a9c5fd8a3529c62fcc1ba8b5504da193c22e8305206a48dc60a817f27e218d410293ef18211a9e5fd837105c2538c3798305153e40d43668a5d154e167c265871d0eea1a9c415832d27f205fc91b91ef040e280a5fdcbfb29ea29ba5fdc37117f653d61829086a9e70bac392827127ce305c9c18194a9e3009403c8136a9df19e404a54ed87763eb2a75c4b70cca4312a74c4cd21c9436e9dc90db232d539e215842f26f1538e1b594e3273a535aa72c36106be280aa71c05b06d60d8454454138c86504aa70c10325fd537e226883ca9171b04a4550bf8e4a42fa9edc27327b547b61b191eca53b108c94e54598c7e5162a6ec6f7296547be36b91eea9b71b4c89554538c86514a832c6d720c91d163928744911b1b44446514f8d96453aa6cc5e50bce17746a054d18bea44a2a55c16125fd50fe380943ea82712f434a5347887e153292ec66325b547a6370912ea2db0ad4a334e578c8e47a21a5c5f50b85016e02d836306c253641b583050ac60d2c19786cd09c20b942658a9327c214dc42b925d282638b472b916d1555016e1af836306ba53641b583050ac60d2c19786cd09c2303c5c88d1f24c614dc92e859f1c5a395c697934700b545b60be916d0a99441e32293a304d20a4c16991070d221a54a5584788697536432087510e5e1b841ae8361070a1b3437994d10ad6132c1a589cea45f040c91754d986d6535c1b094d8a9a30d841af94d1297e27e2a6cc30506ba0d7ca6a54d786c20d8c55954d5940652fc51a5475972652fc608501785a60b1a1b5d01706d54cc6169938aa02f0e6c37982e510f221dc3e188292662405c197835f063e088ca3a836129aa40d42bd812aa9ab1b348fa85e5065e4f8437989fb13ee167c2f3941d27aa2a62a3ac35f202e4cc4a3a855906c227d2a3ad33128fa0d7c80b93310dbe1b841ae8b48a5cb19043ab8732a02f4cc432790170d8e4b9280bd3310c9e53543798879202e20a48fa85e506ba4cc4327875721c60d84a3a5017a662193c80b94d58eae47da80bd01729a70d841ae8a26a02f4cc43278559202d53461b094c986ba28aa998c36323da21e441487c307360b94379832f063e088c99894c906c20cbc5528a870d9620c49f091f515562a4c2f2941ca9934cc4a6788791052016c2f2836123ea1b345435331a3da21e43e1839b05ca1bcc197831f04464cc4a688361154a1b2c41491f50bca0cbc37982e50e3e2a942cf8831109a53242668a92a9a34cc443c94cf10ee4294414805b0bca0d848fa869d204e442453654cf86c20d7451943d587aa0ff2a66cd0502822c62a65c665094d5326a0e8aaa8c1f196c30754598cc25162a63c6390c66299a965c6930902179496551798dc644a41fc85e522f214128f2c66523c9411e0af9046a9831b9c282850907ea53029ccc6cf273147ce39091f2a8d751aca5954c582822e32a61cb290282347aa60c135010952fe32791f6a97b0cbc7f754bb865e0c82a5cc667058d52de320875721e552d63ab8690a8eb2894a3a8a2aa967196c83e54b1952647644f254ad8cba52b2a57c61d0c461a42a56c65b176d52ae12c84c28bc319842f054a98cc24b6aa1ec6cd28790d1e1a391a0a94f03048f5520f8656483aa52c26d05b91f2e26586f30a6e1f2a7f8c5371fe118062658600a59b060c7c551f38ce247ca336c66d25994a8e33087050bea177294bd067232d46ee379853723750d2e172871d0695046608c8154a4bf198494b4601a4be180430392a30e51528e31182c6a91347644019488a94319848be5469830651a439c46118d9a1842a4fc1e324554a9e175831302224a9a8e0c59f2382465aa4ec04f009a07baa4dc1850aa151d61cd9474a293113c8a45493823605522e8c5d11009504631f868e8d334ae434c485984c6216294bc63f2925212611192968f9705040c190c7228e1542307c44b28210e661cc82e50e3e132c1a5c18906961554309860f0f96212292fc7191096213443b886d24bd0d2e1cc82e503120d2aa4cc65d292f210c817908aa8e71c7439c887928e621daa1ec4c928794aa604992a8a92b4e0c0c9508989d242242a754938bea1a42a1bc44f286d41868308878a4bf497c39443f187e20f82a48c65b0e71523e3228294a343429443491a109bd44868908fbaa2fb1bc429b84c9100620a428a917d202945262039148a91b024c0ce548b8d5a168c828830ca91321e441754878b8a4fb434a54858e061b1295ac64125694ef63de82a882db05b49de5483872a51b289ed13d0e79520689e9182a41b0b3c906547f8e0a4782153c5a10cb2089c153547d8c821cd284dd09b17c551ee2fa84128d4306243508550a59318d41f4844d0cc619045f1881b10561f9c9649064a5774aec201843d0d1d4b262f292c8a8330fa4a0c547984b646aaa3bcf37202613948035475a2c21cf2a39c84d23bb42948ee54718cca12dc349545d89960cbc376871b0d9a4f5494b8857044651748fa546fa332210aa36c65d20f941ce25b907328ad4a8e9518866a8d740bc8725469a05e47c285fc667217d)))) (q (q (q (ReplayFast.packedGroup 6 0x49c20e6c34708ca4a5c0e68ba9178a11943738b0f162e45fc37c8ae8961f11940e68ba9178a2c3c86092010ac23122587c465068e18cc37386c717962c3c9008c389797461c8908b16978b2ea423281cd068e18cc5e290a90ad230e25e2c1cd177b0e444174ba995360de423241cd88ca07341bc8ab089bf1914a04904d02fe112426f482d84ce50da2f9d41b02a5073636386e7068e11942b585670be60734a19882d03e629da416c63303e6448454245f386f2278a0e6c6a90eaa3f2c1c185670ac6119437386c7039a1d945d485f319c633ac63f89bf187117ce5d485f30f3a429441694e91a052ea654d836d193d17ce2f9836d150a2a445d3c9bf148917ce64a8a59184e060c81441cd8d521d547e583830ace158c37385f3039a2ef45e28a1917963eec0c1881f0f3e07240a08ba8839b030435487551f960e0c2b184650dce07346818d1d152220b40c1879d207107360e6879d214a20b4a748d08839b072c0e68141189e060c522482da14a3eec1bc8a9a8be7338c6778ceb14ee132c0c18551103e1e7c8148c3888cb1b8469a84651a86158c5d386e1105a2f4c2f984651a861b9c68b8d2918be05042b38cfb01824fec0e6915f0f392e9e37084651a8615ac59c49bf8dfe0e62416c6e1105a1b842328d430e771aa43aa87648be71b842328d430d520e0c233c7551f951196370846717a611941d28c5e88cb1b8423285f3173111963708c4d1672119467d86e71a2e34d439d8cb1281205fc5d394068be71b842328cfb189a2ce469a846717a6315c38d83470b3e18dca1b85f288cb1b843638347137e270c3738d1718ae34d46268b3908ca337c321873b1962119c5e986ad0d5619949bd8451096e249413a8b9918aa514c24091bf0af643ea62ac4b708a2199432183470dca1b9c36386ad0d560f8c2de84a726ea1a4c2f291fb21f250aa626c6e10e7632c41a386e71a2e315c2338bd30cba34d4626856919f53136265871b0b3e113c5b2883d0c6e2e64a04817f189a317a5b2c44f0996206c2a744eb89960fa42754b2d81d24d5a39dc6e118be1b842338bd30dce345c1a386c70e760b9437c859f10ee4f5469a44678dc2119c416ccb106c22aba233c6e1165a1b8462b86e7068e1b1c62a84671a6917ce43d8b6488cf345c66f89c3137e119622684cb0c6a0fa438d859f105a2f8c825881b103220ac3f3883d0ff2419423384650caa13ac123843101ca05942f94c5584e21b843738d170d5a1aac9bd8cfb1a6a196c2278c5498af1b8459686e10c1a184c69a86e71a2e31562658c5f0df2458c83e4c4d8aaa1be49cb45d18ba21462623c0a71d3130de37b917e979345dc28c4ba7865a21f45b2d03318bd2cb61c88c5e8fdb50eca04471f8e3e0b940a086ff22e11f2e37d87ec8c071c642cf943710de465a1cfc4cb0c664b621a3c6e5068e1f2c1bc8aa2868f1b941a386e70f960de45404347868e1bb43e586e506f245fc54b43478f961b941cf8b650ac60d1c33487cb0dca180c1bc8a8c8c071b1c354915522fa180c58ec86d0e512a869fc906929b5290e33f862e868f290c3e586e50d8e2c743768b2d29060ddc43b8aa113f62a5c1a391a1286229525b2c6e5154e2cb61bc87ca963b1b943e58b1d18d90e7e1bc8a96868f0e7c377860120da0d1c43b4b1d8f961b9458e837915412c765218659163a0e4c2b387cb0dca1b1c2b18bc9044e0de454b84cb0a1e1eec40091d919d2030496c860505592c762b386e5165a15ac586856316ca2c72596c56b16592d968a48b2494871b945218ba70f96016c1bc8a0894cf190c85f4a4394ce290c37286b1186e450c5b24c3794861aa433783050e9d2f2662a8c4d186e45246234a678dca1f2c5218a6714861b9462b8b6494cf0eb46364a43979232241c187cb0dca1b1c1bc8aa1148641b41bb887910ee27ec414886923ea536c2f28a670cce0b4c5aa4c8997921b943588c891926450c64d4c938f961b94644836d152d3226376917f0f952f263e586e50dda45fc5e44c6d86f22a9a62bc6e50f960d8c358944906f229525e7c39129791f2e37286e11a761b9c68787cb18d9210e9cb88428f971b9437087cb1a7a2f3c59885690aca34bc67a95011a492f3e37286e10f9634f462b83a7154a34ec3738d0f0d624864644948910ee2f3c69290a504e2158460b8d2f287633d2644c6ed0cba51a469747cb8dc21b945528d3b0dce343c2b58b310ac6349469787cb18ad31f61c9903898db315c02d8ca696cb316402d8ca895f347d4620477180b6290213cc27908cd17ce3b885f294af32ac95b8cad0c821d5c52b8caf0dda1ccc52b8caf256e32b45b28c8918fa2be42ad8c6d29023272416cbe3105a47ba52bd2b7195a32743a9856319262d946448c7d15f2295c0cb81831f1615dc7c4853719552d965b28c7d15f24e743aa8cad195e32ac3768c9d230621dc85293b114ad2d9664e8b6518fa2be49668a5697db12f423f4b65aa0a32b463e8af90aae15f40cb8c9d14ae31b40c191ad1eee32941bf8381035a2fb45b28f0f0a02468a9a0c445268154162ac8a5718fa2be464e92cd832e4b329e5c3330d9e1c3a63ecc9d0ad24f2c2278c7ca7971594649856b0ad232bc9e58c7caa0721a48cb5501889e4f2e32d93caa9ff1bb439c54fd85c21b6c42552b786f2295a157c6f9256d07fe12781ff055e) (ReplayFast.packedGroup 6 0xd1c0e685e7014a34cc5cb86030ada12a42f280a5039a0d1c1eb84130e5634821ebcb970952180c2b680a507ae33ca5cbc0a50dce3432301c347039a179c2f280a50dce180c6868d330cc22e8a301c643068e07342f385e5014a1b9437386a90c06345433085dd0b7a12f43498b9719ce11445c34b97889e0d1c05286e70c0612a48cb8867217a53a4683856516361fb62a981831511180e1a384a9039a179c0528bc10cca19843338cf917a218cc8cb860310ce098c13390bd172e1fb452b4bc18bca02945d1c30525b52e1e5068b3c96eb3f842d68fbe967b1ab4355862f090a025414280b095c7113c5718c8d29c6310a571d409279e2e1c81b8bc0933b3b5c2c18ef68ff71bc48ae44a9814a1b840e683470bce350433085e50dce346c18292db19c21aa457187fb19fa1b9425485bd13391fee2098d2b0a6e1bc43fd4af981e20adca334ae3868e029437081cd0dca1b9c35484a90b7a0d1c37380a50dc2346c25e8ce107d215e4803499d868e07342f385e507d2117405286e107ae2acc6a085ff0cc21a3c3228b9b27da311a254c5e71a821984a6c41d183a24da21ebc3470c66465c43787e726e612a41f480a50dc20c1422e86e50dce1abc2af90070b7a0f5c2008403201a01f40409101091e167477d81db83b607da2b6c0a510b61b9c66581cd0ada31cc02d8c3293330294182485b8ada07344cc885b18d6016c617485b9332216c2b68347232e219c85e8fbb06c6159c63249998dce15b4633836310b715b40e686e10dce3324638805b186115b605281cd0dc21b9c2b68ce11992335c2b18cd10ad6159c5848c31197646ec8a38fba8adb02942b686e719960d1c356919706ee219c3308b75217a137c66c456d8ac6216c2b68669068e1ab44cc919710ce42f41bb84df16e1216e2b681cd10b60d1a4ccc1cd0cd20d1c354919722fa21b242dcc2f065e465c436882927c2158c666456d868e1b9c8cb8867217a15b42b58b028adb33042b6818314c115b62a88553099a113c65f856d196d1ff61bc8a748e5714dc29ec3e929b61ff48cf453b8bce1caa23cc37914a50ba61978a3c814b1b9c0e680a505d211e41b186ed06ee14ec39e948307060e4429e8b3d23262eba29ec56927ce2e8a23cc1cd0dda0ba429d87390cb611e48bf80a50ad230d229dc347252e0ba223cc1cd08f20ba605281cd068e1b843638af9183e0e4419789e9243214dc43c882910620ba42b28d2685d302942b281cd068e1b1c60f8391243221e441491f50bde179443f87670f8602945718af913d214dc29e853b0dda0cbc1b581b30b3e1b843548c971332267468f866121be2d54a2e822319260b341748323178e0f4442d899101b644da60fc6e1039a029457c86ed0ad2314461d916129212be60e686ed0dc21b9c57c873d0722310257ccae30c86073437683470dc21b9c35886ad0d561aa443c88770f86429457c85e50bce344c33090df16aa088c1278c4103fe0dac1c8832f0c5e322c18f8d0b08921a942aa817f26a12be643c8829039a1b8437386c715f12f161b58c50975342f48c04b59a05e5242571cb5915c61b843738c41039a2d6457186ed068e1b846188c5122de426c625865b0ac230ea5d1c6ed0e72196c60f4b59839a2b8c05286ed068e1b9c3588ba916b22f1461691ad20fe05fca4193cf17452f165ac8ae30dce30f25accba9039a2b8c376917f185e0734376917f0d8e0d1c31994db23c621bc43383830fce40648c987390c162d648408a4097530d1c0e683630c662b8c37686e70d8e2ea48bf8c2497531bb439b8c2123c52b8e0e6847915c6073437683470dc21b9c36386a907220cbc90c887910ee1f0c41490a523ea20c42f28d1321be088c18f86a5199244246854ae395c602940e686ed0dc21b1c1c889e90a6e2ea489e856519a12ea62b28d1e95c7073423cc3470d8e18cc376839123c509e631b9036814b315457186e1014a09e46448877214a47c40bf940908f22afc1ba89e488f302945718c8910ee42948f881cd10f23eec4018c550dc2060c23c8a790ac252c223cc0a515c6322443b90a523e21b8462a8183148d09e60528c5508f22b8c3708afd04f248045d4427990ee42948f8818314b5029662a81cd068e1b843638c8910f220a40528d310bce47d462840a58dc231546368c89165221e4414887b1056073457186ed0e360d1c2cf86c70d521984a508d1f0ac233c462891f50bca437c5e28bcd1926335c31a83e923de09e40528b9099271b1c0e691f50bca1ac45aa82b52285322662a81cd0dda1cf4370839707222baa636cc5508f21b846504ba998aa11e45d44c57872e0e444e84c558d8e0d1c0e68ae30dda45fc31991e3072e0e445734c4f87520e944e84bc58cc250742ee8223178931361b58a468fd30dac575447986c607341b586e106c2291a052c3e90c6a191435686ab27460b4c134844908f20a5410280a50fd247ba5e5c2cd28252b8e37386e115c62c64626887910ee1f0c41490a518821b9c3708b19072e073437683470d8e1aa419791f51062179468990df04460c7c19186a5299a104c67290e51a152b8e0e686ed068e1b1c3198bcb23c60e445714c4da31607325e5c1cd0dda0d1c363863325c52f16202939497531b846144ae38dce2b8a58bc86d232d2c3e0cb927104da0a5213cc7e7089609e4307446581ee)) (q (ReplayFast.packedGroup 6 0xc20ffd1990aa507361d0907c82c7535c52e83791969042e052803f007a0c42083c0a500ea00fc01e807327a103ee052830d060e0c4a052c2f50d8e0d1c0e680fb02161bc4264853703fe1c740528633232e4704437886d10ce20ac3fc8803105242f41f384e709d21c443868fbb07ca041c0b185e708921454863840b062e1e640a144499f76132428a91f10816060c3ee40a5814a1d5405281ff039a042c07d853709920d1c370916f0ace112465d86030ad9112605286c7039a03ec373810b03fe198c29b84c90de21b9496d85e50e1a215c42a90a50ffe145420284a90892153a254c66325b6504c12e84bd0c861aa47e586ad0d5618bc5c382b1269a11040178a170bf907fe05281ff0dc212a405281ff0ace1ff2254c56719e107fe0e6810b01f614dc37880a5068e1b1c26f84a90a7a1764414870d0bca07fc3aa925c8bb31b1c1a384df0c662c7226fc0a50cc61b1c1a381cd021603ec29b848d0992167c2ec86e10d52119c5948c510e3e32841d684de8adb1b842b68cda8c07195c43144df8bb21b849eb810b01f613240e686f10a6e14441a386c70d522ca46788bcd18a2530c8ec865f065e20243ff88630f8e21546988323238a1c4a0ffc0a510b6335207dc0a50ac607fc07d8379151507fe07d8347232e219c85e80a503fe198c08586c70d5a137c2b3839f06ee2de22ecc56b014907fe35480a50c060a6c2b583b308cd03ee3ce86e1039a042c3298c4b0c060a6c05283470dca1b9c354832f23660ebc3318b210e5617942f38d27287e437c2de92790f922dd412781ff20b600bc013802b02aa1764a0d82dd15f24a4407d87ed9dd63d740dd8f9e8bb31aa486f80a5287e198c35686ab0c8a0a5c34785d9093211ac22d47c9859a0b3c348864517191cae37080a5039a042c3298c4b0c060e348d983af16421b1c1a3866323ea2174430882b0ece41946688bcb065e0f440f98a928c07042c05281cd068e1b8436386a90f3a1f243f6872b0ace180c5da47ed8ac602923e4c0a50ac602943ce86a90eca042c0e686e10e561f241b18c228f931aa437081cd014a042c3ce872b0eca0d1c363805b0ace31dc301c39f0c051e764cc810a8ebb2bd402d8ae68ca7194c625472b978e312c3b2865380b6325a301cbc3188a1d9402d8c8e8bdb01243d643e787ce17b42d7453b8cc64312085c10b0dce14ec3018c868a77042c3738347014a14ec39583630c661b1c2b1865319091cee26681890aa91cae29d836302160294373856718e9180e1b1853b8dc21b9c0858c8b06c22a1a1cec189089e0e743ce90a50f921554352906289531bc420386570a75042e08584a9068e18cc05286e70d8e1aa42b187550eca159c5dd8bb90ca62eca2fdc7491f7112a60e6810b014a1b9c358856b0ac61d542b3829b06f2276453e8a3d14e2050419780c101364efa085c6e10dce12a40858bbe89531cec052410b814a1b9c3708c41071a31045438d0b0ad6158c58c8d05299a159c0f9818324c6072467291b521c9029608586e7014a2a2437083791a350f5e3308a1684f3167c13c42b38c8a17ea085c3d70566042c05281cd068e465c437886d10ce20ac41490bd20ca405466c8cd31f76158465e43d78dc202940e686c7068e042c1598ce120ca20ac42e8f7c8567042c05283470dc21b1c1598d370c660f5c05284a90c5a189432183e3097a0c145c3869487af496c8cb42b38c061cac1eb810b014a07341a382b3232e143c4338857217a40548f885611646060c54a42b38c061cac25b84cb095218b4312864307ae042c05281cd0dc21ab435583050d2a158469585370de2405442a87ff0a2a101425382b3283d180e25483470d8e0e7c05286e107ae2cec3128643068e12f418286950eba180c8af87ba8ebb190c25e86250dc2029418286950eba18b41308b65097a190c08580a5068e167c37086c7105650dc2d78bd707c60b5c59e472b87ae02941a386e119fa2c4c8cb8867217a29ec0c191f089530f5c05283470d621ab4355937b09521cac6798b13232e219c85e91f102fe062460b8c828e570d1c25480a50d621cac60b919710ce42f47dd8a9f06da328a395c347095218cc36380a502160f5c25e8643232e21bc4368867105620a485e93b90b5e3eec10283e313461fb4088830b064e1caa3f6d0fd273e065484f93fc8e57042c05281cd0d8e1cac38744a98dc2029435686ab26f633f4254881910521b1c0e6810b1ef9180e16686050c6e2e6c16982a917ad12a67dd8d3687af029437083d718c60de41eb80a514910f5e0e6805b021602941a386e10d621fb442e885710c220ac41a90a510d21d9c83284a9136e0f5c1828d370c0615a45eb8cfd274a0e341978d410cc2504c16683d11566068ca0349b7a32e32d23f6c1cd02161b1c8fa472b8de6314a301c569279e50ec67e44a9a32e33821ebd197068d042e05286e70d8e0d1c0e684a907ae180c085856d0e5611348cb8867217a1fb458d83d70c061b1c3738347039a0294254810b0ada18cc8cb886f0e5626dc38c859f0d622b8c0bf91ac936f0d1c30186c70dce073405284a907ae042c2b6872b0bca339c20991231a0d1caea6d88670e1342f45f1410b8bde179c2f682f519ba26ec4db8d1507d2132c31994db154221bc436941910561f9c3fc870926f2487427584e7021603940b2911687af) (ReplayFast.packedGroup 6 0x44bc619486190c2042c0be83bd1c5521862d28c5d0b46307c62c44df8b4a31742d18c59021605f426f8c1f1c560f0c70a44df82160e0c310862910c20b145d683b59282250c08583830c521b04940839306b62f44576410b876a042c30c86ad0e5e301463143b597aa042c2d1817d0d8216a43568be718c64b9c26f830d07692f9e2f285a318b2436c102868917cd2f562d2810b18ba168c62c8bd5183f179c6304bd58216307c63192e702fa38ac36086ad076a0f245ea830c983f042c602c37914912f9e0be86290d8218643568291061a2d741be8be6966f16942d4824f046915062a08dd4943b03bc9b74a0b9b3e07046b649c9807a16a42d38099022200c24dcd4452846279a430c5a50b52094e12982348217042c1dac3b525ce4f921dad43928410c0e1b98a3483b3368c6d885cb1b51042e356817d0d820c342d185a9021601b410d92e71391042e36083030c52042c60b81d90e4e058a0ecc6c10c520c0c0858c170b4a1ab40be830d207a18841688bb1196a4b9c5cb894d058e0b140ec83b682170ed408582d1a9ca4b9ca6b410b82fa1b04085862905a22ec41a98bd107750b460be86c102161ab41878111211a02642d2830d207a188431482c705962e5c16892e7196a2acc1d58b3b23a64dbc0f98c050a8315046e743b582fa1b04356830f03ae0de41bb8a1d0566280a181c5a50b520a6c11c8861076a37f40be83031c3d218631486c110c2305a181c32f0605243e19482071bd521862d285a9053608e40be88611bf637f41dd81d30796373a430c861053605f42d2890f044e26e45e883bb166e2ab470f81f30632375c6d3816f27bd218614d817d0b4a307c4878227137230845e883bb10c23834505829f1ae9308631486c1182d307e2d285a9053608e46fc817d079237ea602cdd5035a4bec0eb8d8e97ab2e5c70a43039a7e31841138bd482fb0c0c0be925126d505f60be8338970f15948e9417da5da0c0c02086bf0b46169c925817d170e0cfc040806b07fa155ca604bcb95622a8652494e314b920864108dda937b26f421984311c9526f692b8e549377109c2128e5488e7168c2d3847292bb393c2e58e009043373c2e58de4866f16942d492a0860726ec18192ed0c421afc30c86ad10420c144ae850b0a0a05dc2c78336904326ec18192ed0c421afc30c86ad0d224a440bb850b104225762d185a512ba34424ddd2ed02f90cde948869282fb05f4310861925220cdc3484303a5da188430c8e61060605f494883378b2a1a4a181c33724920c0a19bd2ed04b638541e68aa11bc90c0e9768e3d1caa2f2c18185a50b5208d49768e07137a0cdc0bd81771bca36640d684e515110cde4dd8336937b188431485a5009a405c48749bb8c3218a497c8621010a0b6c9c589bb05210c0e4de86bf0c521b0430c86ad0a1605dc19b830302c6272414b81d7182d2f2e96a8c0493932f2c4e44c05a5da16a42d1821b1caa38f435f86ad0a1630124dec6c10b4616a435692e704364952487c943137a089c4874c058d821ab418992411b321394602495592aa37925e8c18f032242325e5c37911992f0e16383ba978304f48a285571bb12efe0f28c1695972eb41c78aca977718a436085a90b4e24345d6890f070a2ec4842835a97734ccc0584bb5888e2e8a5d9c1ab0342361a42dc25f10b52e8e12e853c972f168c2d48944970f18842d185a70106096c5aa83fc96eb168c2d2825f088217f2410c8211b352d966b18db11c32372a59ec29311f92c8e6dc8dbd04fa352a17bcdcd05ee375258ec3cb1c561a247174b1b80ea01c416e4af980fa01ec29e4ae7860a346a571c3e30a152a8631086190d22166c34949bb807e18a430c8295042a03e4042447588ea0ff24dbc4fb129d267635f85a30b4e1ab48568cc702fa05dc28585091333155c1fe495d9a2a179c68c49559b0637324a7c43f26d5253670592ee928b095410d492b80164a22431c1172611218670f8e0d079e375a42ec2e1063d216e222853c90872ac455385e715591ff630f86250d2117662ec8876878f3fa480283c71f711f761be83810bad1f2613c881a8f6f13348c2479d8cca014c026845120e11cae32d94fe8e3f19a438087b68cd716042c185770afe01ac029804d00de14d439589450ac2159c4a6894f12ba133438f8a570cd6129c30e89550a9a0cec8c289588e571cac468856b0aca25744a69501129d1cae2bf85770e56160c029801f003a013429a81b30f3a26740da819d1d911e760dd8fa9091e3eba395c053009a013c7b18f65091e3aea38fc6fb003e0074026804f0ad2159c468819d129e257487f86550e3e41f44218879100645ca38fc1bd03723d12389c6650c3a125434746e784c624aa372c6f9072243aa370c651107d180e15e8864887302cc05c864501290e760298438855b03dc07f928c85570c949e182ac854b0aac30682a484cf0e241ce844f04ce06242aa83cd277a206a249c44f29d2447424945d9a14a0f9221bc0cd229a471a20cc437083115b637b907c86b31bec1ac453d8b4a168c2fe4515860214321edc5e30bbe0f6c9d044e9814a49e411882510619137e12c821a89530c34128925488930294189830f04ae46aa153c263059e0a9a1f3d0bd2032154c2a8860b0d3e41f21acc65706b10f962278552868f50241758ff9227e409ca0643178126))) (q (q (ReplayFast.packedGroup 6 0x35ba0f4cb5d0b4a07a44dd4249810609243458e11185a2d741e78b751c49092635f86ad16ba020c21e936b0a12168c2d383fd08ba04c46af8c2d01c221cc86684110066395412489bb24a6380c20f886090e702ac812808b1af627246e2441f9abe18a430c85a519564ac414b8df1050227f2124c0830262357c20889bb1caa390c0258c2d01c200cc2d185a716ba10f41fe845d0d7e1ab49b58509008201444398d7b01e6272415b8dc51c22022c12480ab19921de402b841f298121ce07080330b4a16a48128779046a107e11d8251195613e2208cb5d0b4a07a624c905c8107394c6168e4d16ba168c2d386190262189c24383fd086a107c20084e1187605a4041853f102207a40748d610066391402590cb0496091c71492b11be507a65ae85a30b4e1864313848707fa110472d4083985a39345ae85a30b4e18640988627090e0ff421a8441083e020c0408c3b1cb607a412584111c511ea65d88a6a882316942d492b1046a37a213fcd4f2562355a0f4c51104fe07a40198ca725620f2c6ab427fa66a261a0f4c51102d203a486587a703d2391498980e903e207d40d9859d0eaa21cc246857483d339142888513242636ba0abc5110a2636ac0f4816c826330b45ae8475026203a472641318822396c44185a316ba1afc35681570a1216f4616930108ea10444de86b31ca6365c7228035009604c46e383170a6630f43d441318b462d7435f86ad02ae14242de8e4508ea39344418c3b08ba30b49808131082226f44ba827f0a22269c6be81e902a5269e0db8c9284ff30b45ae8475082226f40ab93011106168c35f86ad0a1216f4722804b1b2e00d472986210c3216a43d485650ac249ac6be8693248609fa3d4c5a30b4a2a3c3d48a8c92eb36bc61e87929107055c2f7c5ef185922066e3819f1b2d1ea62f485e7023d17be0d68d9682af04c42088b5d08ea30b4310862702ae2724939831703ae13840298c05258a129c22e85ef1afe076c62589748bdf014c18b8cc1137a1ea42f787f5102612cc7258e4126a636aa2f7c0430b4617bc2f385eb1102019a2f7c0430b4616944d388830bde019a3d4c621137a186434983171982168c2d4924317a1055e0ab8339185a1ea43d6c1a31b8d1ea630c86ad02ae1cd417a92b116ba11d420889bd185a18843498bbb0f5205a472947a98c4218645ae84750d2603dc3608629182e1ab439a82f5256230b413f8cd90f5a024499c932508ba0b4c06691c3036612343d48e4c8f5b35bc3d68d7099b3096c4424bbb84b61b043148c170b4a16a46e28db902d21eb411a8dba8f5b00dc02487ad06ee0d7c52d4929809e2eea0abc15708222d7423a86210d82168c30c85a90d5a1a4c921830c82af10440988b5d027a04dc01284750082188431485a30c3216a43498157248646fc1fa931082af009400f86210c321a4c8df80f705b20212098cb5d08ea10444de80410d7e168c2d485a70d5a020403f806b00f2055c9b583fd29821384284813100ae451410e8e5b12522f467298df317a236ba29ec42f095a42cc29f4411985a2d7422081f10a7a097c12e841099ab06dc3af4ccd836a1e12665c0e701c2354a664ccc10ed643340558d60937726ec72184331c8d33060b4815b1b5932de2898058995f012c0248dfe995b30f47224cab82d2059c7124ca7806e00cc6a7427f808a30b45ae85a5036e329c0fa829b0f421e9c3be9259091a417413f90cb006e37bc3af8dec84ff08ec13f8de8994f06dc8699316994b03a49834c9d8b4a16a43b58de9261608cc7054c93891e1ea2645c035006e362a644c1ed0199076e72a930d1c8d03be07781da8f0b042482340ed9bae373415b8dcf03f2040404880ed1b1218a436086ad1b3e0c743d9831306a61e143d582fd2606049c1b48bd898db188430c869298c311ec99c4c5984be41524ccc5a30b4e11044cc934c98ab10d44cc85bc9747188430c8ba298a71864310868f17472e8c34a4c4b9c9e123c7234c47913e22f41b5889a988b12dc82e4c4382b253820b5c42502d530f672985131b5d30ee35f85a30b4e1ab420083fd087e142261ac0f526dd30ce0d38d88985f162472844758b46169c21e84748e8f168c2d3809308f61d1c9a44317809e045c18b4c2d985a15f42c48e5c985b37842bd8de6984b166c72e4c21a6d6020409c4b5d96ba38ea60fc45d0965301635986bf009e014c2994be7821205125eac04d23b52f469138e589777043c8464bb18b46169496e4bada85202c25d0c345063a28da4e4c04d13912dae34382fe883316942d3841896bb15ec71f43178b52169c01d8316856f093c15b827e9597092427c4a0b857207824a1c0f502f6509a487c17b27bd218602482430ed50ed636086ad061e49a2168c39117410b1606d80e71ae505f650581b5036e35a2085c10b076a0b140be82d1070a2fcc1b98cb4858b042c1c186290d820d4a0bec3b502160e340be810b07062eec565417d82160e0c31086290b4a05f481e82c505a62e5a0bec17d0d821ab418644df871e0e1457f42d1a5ce0b441da810b070605f431486c10b4616a41a98ca916d60e345d884df043e243c5f944df8c4218a436086ad29160c345cb82c4876b218463184df076a2eb4169837716b9218626f88610d121ab426f92e716ba042c1c186210c522cdc1da8bad059629249928d65014e) (ReplayFast.packedGroup 6 0x14440b4814d010e06ac6ad851324263522043c4e10c421864043414d89c2188430c8d4b1766021e096869305ea2672025c08316ba11cc4de8045021e169c2d1800508ba100427085010016012c1fe808100fa028c61681690e8e4ce40598025010e053401a81db0ede01646e08d6b0efe144428993271b3a06cc0a7414d9b22361c6b3848f19aa047e3c187f50961012e0518c2d02d22d74239804b1b2600d402c400b96ba11cc6168ca526724b7a002cb5d010611cc616814d01062d7423989bd008a047c0878005014630b40b4832702d6087c098800b0ed6019c86687f502ae11cc13e850102ee12cc0f4427d8966364a124c0f12259002e0518c2d02d20c9c09880670fea002a10fcb5d08e6168c2d392d308f6364c6c8848f2672359a0b5c08316ba11cc4de8045021e028c61681690b46169c01a876b00ce43343c387f5000e002c23d840109c20164259804a80172d7423984b31ab9001e0228c2d16ba06ac055800b2512049c27082f5198e4daa002c0a3185a05a41938b5d08e601042d185a7000a13849b5840100de020423d92df02621dac03390cd0fea12b47208d5d02ae07a46e181ab015640940038d790a26218c6d5415783424d0a098c035006e00cc13f8d4681470cdc6574005985a05a45ae84730b4604c40b5804b095a1fc44078545000a15ec72440058fa613e4002840b0bce25fc2ab896680971444616816916ba11cc02086270c52168c2d38e410096144c6d581712426370c0ed8d9325a624a40ab80a283b7067c13e416b96ba11cc616814d81ae329496f8091269104c60b4853f10161f6c09880e901ce32947208e0f081e0adc4ae41318a7e204429e931d1c81043e5ae810f0105047e616816916ba020c23985a30b4a169c72780e9023e417421a902b0b7a12341fe851109c2117429e411f985a2d7404184731c9e03a40b489bd0b46169c723804b023e358c019821f0ed6019c3b790cd0fea1e940fa81b302624dac200807d08ba02ac81284ad010e35fc24680ce826330b40b48b5d010611cc08f8d63043e393c07489bd1c8e012c019876f0f4a07d40d9876b0f0e0114270850100b2366428881db251205c4080814e823f391c0258c2d16ba020c2398e4f01d205a44de85a30b4e4b4c23d8d99080200d4270811e808b2d740418473137a30b42d185a71956053409880451caa393c6b180e925a611ec6cc840107fa00d427084351c8e012c08fc0590ed6076c3c38317250e372a022cb5d010605340988c2d195611cc4de85a30b4e047c2708501008a38947118d571b1e03a423d803507fa10d4710804b00b21dac28987871b4a4a1c18b8dbe808b2d740418473023e1404124814d026230b465589bd008a05aa13ec10525fd05ae0418b5d0a0213842398c2d02d603a4652855726723572124c6210c32322c1da8692808b047c5ae8083029a04c42398c2d0c42168c30c85a5008a092438589ab1366155c2ac896d13861a3c3aa86350da2042c1e290748493357c6308d7a82d7020c6168b5d0ed6019c3c38813265a36546af92870e8e371208fcb5d010605340988c2d195611cc4de85a30b4e10042de845d08f6356c6af8d5d1aae012c38580e9023e4bcc6a380352169047e6ad804b1abe1acc35f85331a92144c4ca811e829b18a42d186190b4a16a411d814d0496091c1218deb1bf643b410d414d847616942d48e2b048208d47034131985a03840198cab16ba020c23989bd0b4a16a40a68e551c9e38ac10f816b09c214040988d99078a13b41998e37025a08cc3c594f51c0d05ae7158c2d01c200cc5ae85a30b4e10042de845d1c8e012c0b582fa843f30b45ae81ab034236641248dca829b020c6168b5d029a087c0d581a11b1e36fc124c5010222308210fcb5d010611cc0a68e231c4a30b40708033195626f40878e2109f21fc410f81310af6248210fc5a30b4e307c20041e99b2649cc6e1414d879630b2098c4e11176430a087c5a30b4e3152041c083185a06bc0988d6081930f3c6ab4083810603243438e5c8193020c09885a50b52032403d80ff046a087a064cc2d049205a42d185a716ba020c21e83fd08ba1afc356936b0a1204c42d285a90bd2332c43982350476358470980c9130640ac4dd898704fa272420840c9985a04c404185a30b4e2d7421e83fd04921ab44398d610b4a40f465385a9046a08ec03f82390bd2332c0b4845d0d7e4dac2848041021e24a40a68087019202ac20f81e890e717a4098821f9ac243246168131199609240b485a30b4e2d74041843d07fa117435f86ad26d6142402085a50b5200cc4418983205626ec657876b015a433413b80ab204a021c0458873211a04cc088821f164521ce0268d7c8bd3092409885a30b4a2cdc439804f00a6301445c88b7115e07640ed85130bd225d46ad4873966e2d74041843d26d6168c2d383fd026201044398d6112eb2cdc616824902d2168c2d38b5d010610f41fe845d0d7e1ab49b585090b4a00cc0708883130640ac4dd8caf0ed643340559025011635f44e48dc6910730b4070803302d22d740208929010e02ac8668e5b1c0a10cc43041e983d2435a439c6bf0b4616a411d8de92982087213ec0330b4602b43b7827704fa1de482893431b71107e2d185a7087a0ff42d2804b008a31146bb44118066168c3b780ad0ef209dc13e902520a2)) (q (ReplayFast.packedGroup 6 0x374415b93251b9e4b9c60b804b1bae0c741a28c2880c71b04356830d025e4a42022cdb702fa168c2d285a9166234e40f782331041010e01d85a90b4e2f52005c00b000e010c02285970b163782022c0e5000e37742cc8e508087002c07280070d661afc02185330ac2019402240438016001c0218083014602ac0318d9f019316446d740ab9bbe164472940a3800a0f8c3138619091216442c78de680c7038c06c800700be018c00285a30b4a021c6b68dd11bb61a2c15b83d30a2620842068ccf1a461f6c1f4880b0a7d021e2cd85911cb9020e00580e5000e01166178ddc8087002c06c80e50b4a169c20c841d094635e2005c0071a9a35942c98d60800f018c00280e101b6001c00592df1a8a1a2c15b8d631aa2010c6ad83d30b9601146a4938f1a9604240da8083081a1e644c840838086356c289857f1abd0116070800b000e4b7c3458d6301b6351415b8d510086356c2e58083009a218c0224083800a168c2d2803f01062692022c00b01c2001c06d8d45056e354496f868b1ac6010c6ad85cb0c521b042d28d4b182e295c1a28044810716b46a740459ab20ae49c8400b800e03a406b800b194a013404882b71c02020c0518087008a0f0471840a38b52168c9218def03ae364c98182772711021e074800b1b56001c65282b71c02035c31486c11b86305c0d1804b174238c2025c0910095020e074800b0b52001c2d192431bde329415b8e0103f2013401d8091211a040402f80d70c521b043d587af0f16021c6d580831c620ae40f080cd01a215cc60b885e810f00ec18b892925d2364c17e81268107017c03080d7063a1eca025c2b91911002e00380db00161a346c0404389360192005d38f009a00ec048908d000e0adc34585a90b46490c02a80d70d82002c24e80d10536211c0258065101a040400285a51b3a36846d18da903b207e41e9929514ae010c3da40658b4a169c9b8404b800e1a2c3468e60808b079c15c80cc8087001401c85a30b4a07e42d6875b031634b2005c0070122013401d908d0b52168c921810125d6001c15b805f00c2035c6f98e051b8e07e40da849d01a20a6c15c8e33063a08a40a1400781ce03a41628ccb1c1e02449758e12800b30b40058161006a001c5ae800509ea26dc61d845d129e138402184751996148c022804b01061e8c3d280651aa62b2c6ad4083985a2d7400289b709ea010c23a8523000e332c0058161187611744a784e103ea06cc043878700ca04a493d8083020220dc6a44087985a002c0b08b5d000a010c23a80071996012c02285e5006a021c19b90c901461dac21385951c91021e0218005185a07c4003859505fd020e0038c2d0192354a022cc2d0086001c0f8808316d60112041c04310b60112032d0cd0f0e24ac055404596ba001427a8e5a8087001c31086190d2a1604002400780862d7400284f5136e30ec22e894f09c230b40058d6101c2012c7228007008a371a025c5f10009001e6168b5d000a13d40218d6101c218644db8c3b0c4e121c3458e5b0016058401a800708ba109c0258d7d204a1de486684f910c2092c70283371c51012e5ae800509ea18644db8c3b0c4e010c243868b1cb63584005894f09c230b4020804d056e218c70283151b5d0116943922102ad010e07b85a90b46490c5ae8475000e001421f8041001601149f781990c4e188402984a700a2010c0278c2d194a05845ae8005136e1ab4360831309ea1694722804b1bde35e46d582fd037648bc4918407122d012e5ae8005129e138427a84231be636bc702823d188501165ae8c2d08ea0114074804a808b2d74002894f09c2002c0038c2d02c216a42d19243136e4bc409687870f1211d42d2930b0466012c02285e51639012e1e58e22808b30b40228b5d000a26dc64584f5187611742188861193a4a4c93a4045879638aa005cb5d000a26dc27a8d96800f2d7400284f5136e17ba002cb5d010626640028045009600140038243001601146168065066e0112032c08700ca018411d85a30b5236348648d511bd2368c0d583dd04360bd413b92771c321e8c6dd81f5037606f46b8810f1bf9021e03280610476168c2d483371b1a35446f483dd04360bd413b90c9035649dc3d181f5066e0f046fe81b30c521b042d285a90466452c60b8dbb076606dc15c8d70800f002c002806500c208ec0228c2d0c52168c30c85a91b32001c1ee821b05ea09dc0d680871ac60a5493b87a303ea0f0471b924d1b622d940dd8d7f021f03c45054087808a0014025c0070b4616a492183372191002e00280452562001e19b8de8800b01145ae808308e626f461685a30b4e001472580070a024b4c0bb8d5f24e637140c692f31b59001e002810f1c8601140518c2d16ba020c2398e4b01d239544de85a30b4e4c046ca803509f21dac3bc878700161384200845d08f6001c6af400b800a36546169301008a043c0518b5d010611cc72580e9137a076c6e2800b0e8e357a005c005185a2d740418473137a4c046ca8e4b01d2011408780a3006a1dac3c38e551c8613e43d281ab251e4a240fa8dad020206cc41b4005808a2d740418473137a043c0518c2d02d20c9c2d185a7000a117420083fd09c21404040800b009604c43b780590f4a14440438d471b0a484c5d981f503664b5a043c0a302d2138419381310ed61e1c02c808103b6) (ReplayFast.packedGroup 6 0x3fd205fc03f0082081c0a18fc0802f020c00b8985126e0dac4a3810712320a4c1b788ec8157196c84d40a3810626244e086cd002e1bb438d8073007a00ec0208075127e039c083892d067a03740518e951cd6355427184e50d31028e04189891382039c08380dd00ea01cc19e892d007a010405580a3007a01047f984611fee16547fe40ab810626244e080e7020e037403a8073067a24b40558461007a4384790858f1e4d02ae01e80410147438478f40838146020c05f818b0dc64e744d68207014a02ac46080a700e600ec01f8075067a03747464083810602fe1bb80a28107028c9ce808306be255a041c017273a02fc04186ed127e041c1c8892d0e7a49149cc40bf829e028c9ce80bf06ee268205fc041007e17941f6939d002e020c37680ab0e3602fc2669125135a167c365893f06d60e444ab873d020e21e48ff892c817f010401f85e507da028c9ce80830156005c4c7899b0bce42bc4c98973017e041c1be891a829f00f402084d50a8e142a051d39d010602ac00b80a3052623e485788eb0f6e158447740a3852623c2041c0ab002e020c2ac899f138242bc4bb80a30ac2265a051c6f7099a408436880a28107028c041939d1381020e0558083132e1b44891899e8157053c055896a829f0664055814f12d1066605586cb0b3e005c37681990a6a151c0ce886705264e74474896f0c6e1ca20cec963002e1c6c80c87ff12ca1334863873d0ee60c6c49a4199807a0104283855912ca25bc3db863312c642a42b0895e831b011c89c410785d6041a0c5c0a50dbe24b205fc0170826252c1b589388147053c4d44017817e005c05189710157155c87b40a3817e005c59e89c500e601d40c589c7128202ac498833d0656028a0c5c0bf002e062c0558930831702fc00b837d1679053e01f80410dc605f2097c38f2885005e00b856b029e04bc443417d8c7e171a0b9cf131d0e06947b94017836601cc03881f7276e06cc0a7801702e6244c1b18559125905ce0d9814f02d601cc03a834102e607cc1ae889c82e700f401f8f1105fa3e320b5c143124e0ca449e4143865e0ccc4884017807a010428381b3029e005c00a858302d61434361851b033a16040a181070e62055a0b5c017036600f402085070b06053c00a80a50dbe158c0ce814302af0d8ca67414f807a01040a7850702ae16043b24157807a010435486b50a19053e1d6803d0082053c35881570d86142a0abc6b70b1a1d920a7c271002e00540ca835a8287005c03981b3029e00f401d894b1266050c44e414d9ed63b3c7a5414383e60504889412f86c2233a066cf1528823dd205fc0cd025e02fa098c03d00823c9c7fa84e51ffa15dc7fd412f819a04bc00b8015033504be0668755025e251c49b8073002e158c2b5815112f623540a092d112f904be0978953127a158c2b5899711b21bfc09889c10da60e644cf413180ca26a44cf86d7137d04be03980770ac615342b5813100b604ba098c073002e054401e803b1266252c467853702823c1473a8f43034a2272097c03d007624e429b8f891e6a3a7c0d2889881db0a4c47b40e7927e016c4ab40e381a2016c4a8806512ad034649d8065127d033606680e704e20eb4071866f002e005400c807500ee1d0c06882cb059208d444286830d12518c2ee849f0ae20652073c3ad2801038e337807300e201d403b861b2076034416540dd927e24b419589c081a3005ca4f40cd931603264a089c501561a9a05fc9411316271402d895a815727144a0810729c60bac4ad40a3807600fc03289af1192081c0538e8c81230fa48114083807a01042a3850680cb1b7472b406384d2193c97c405f886a0f5202ad23b014a044a025c4ef09fa1b12021c2852319004e8fa8a368017029451086c714b20ccc00986ed0086296c36f86dd149e29542cf800b14a215944e98a532902012c52588310e1e193425e8a570bca1d5c960400b8e361324005404b90ae1c6c26594fd146d010e05283731441004e52e80a51442158c3aa8a5314a2010c0258a4f273a004a025ca55014a13848b786e9210e292a021c0a514421b74009c37314b5002e29b944d146d001e00380131b3e002c00283e30c4e18640648dab01be35a499c84810b2636d2009c013010e010a022c01f026d010e0058043000a0f8c313861909024ce472680df1af9010e2be80138016001c06b800507c61acc31386bf0c521b042d186190b52011402f8db70026377406f80eb1ada37440268091056e010c99c92431b9e04842408dcd182e018c0b98ddf00aa096c294905509c2082c6f2804b0876375c6ed8533068a0c742898c2280ab0bdc2a08bd906da287a009c00700be36dc08480a3000e36dc00585a30b52010c6b680dd011a3744921868b1b9a2cdc0328005000e376c1e98de500aa018401c8dcf104207e4009875b0fc61ed421680bf0455017e003800b00be020c6ee405f8016001c02f806101ae168c2d480cc808b002c003805f00c2035c2d185a9008a02ac6ee80cd81be03ac6b68dd1008627249218a0b01d902ae0058045000e020e9c28de0808b002c003800507c6168c30c85a90d5a020c05580431ada03746e892430d16255402292e70b8a11dc346872c808b1a2c022806589320192055c0830147001c005802525d63782041c0071b6e002c06b86290d82377406f80eb1ada))))) (q (q (q (ReplayFast.packedGroup 6 0x11de12a829288eb175481e44738e3a537a22cc02d005e0f841e78138887f1d5c843443b872251aa1cec5e525b50d1e429883320a50d161d28344842f192c1369409042e0d1c9f84015802a0e7221ac015298110c600a91e4885b0054a3f441f802a130a20ec01526fd106600a9030882b00548c84411802a463a207c01523c1103600a84da881700543a24409802a4442200c015221d0fb600a909487bb005440a43db802a1cfa1eac01508b10f4e00a909e879f005484e43b5802a21aa018c0150061021600a8084873f1c940cb439982be32da1beca09059e27c21a2c22706890db6331944683af4e640eb885486b31c8ca42434b802a1af417982f104da47921a2c3591066537219bc6bf0d6a1aec3579492863b4c54397431ba1de071c0df8f54843f1b5c10f4037806e17b218ac6d7073d0c4e37994ba86231c74416430f8da644820f4c66503d10c361c884de85ff188c1ed41cd8cb6073217dc6cd23ad0bde36b84ea8593195c3e5416b82b205aa162c0d929ed0ade05291a6852b02948cd4293814a0c32147c0a5062509fe052830e84fb02942db42338c864b2a115c0a5111908a6052914e843f1d44964420b814a499a103d38310e907e6369860083d3114483941e78dfa41ba0f0c0a52775076e38d860e83b3029495341d78d9e4ae20cec6cf23fd06660c18c7c8317073c8e9416b8206049a0b3c38106fa28d205fc379017d053e00a83f909b2427484f80af09110516266851923d61fac40241439ece070477d4107836e3aea073c1b51ecd038e35486af0a6503760b481670e2102f622584ab017a1242068d4eb21f6097425b86430cca1144a2b848101ee0f8c0028925217e0b72065c4a5094218ba064c0a50621031e29091b6818b17e48784055802a4d02025c1790096015205fc37306ee27aa007c7810fbe0314007840881071c94175869680ef032c33883ab22a101d607e936e80e70a8414f8fcc80e33b8476e829d1dd901960328fa307863e7a032c3cf17f5010605282ef062500fe0af8144807b0a3c14a81fd043900ee06f848f018d00663218661097617dc3474015a76e005200bc62d0909005600b8015125a00641b189128033005c00a892d06ee238c322826d25f1005e00a8083002e0dcc4e3401786e6005400b803f0082242c00c89ad0c7e041c2e189b50bca176c0684019802a2704199807500e60d040a78015002e242c01d88f90c8a198c00c807500ee08c449f8839136a16943808a17209a158c24f403b802e00fc13b82cf040e2c6c7de401b9d260a047df401580ca1c9c041807300e200f403a80770eae00544d889a9116a038c9ce856312d226044c7854d0a6e006c05380dd297e247c1a0812506663c8a00dc065130200f401d8e6d024a1efc48f40158eae005c00a8909002e020c48689070d96038c9ce89032592241200ac757010600544e2899f01c64e744b589850dae4b2200ac7570106005c039803d00ea01dc00a8b1b01c64e74a5f8341003625c44b08915017e158c199854d28ca258a00dc07500e61d5c00b8015163652fc1a0939d0106010403b801b1192229c44a856307d20ccc2a68ff11159006e3ab8017002a2c6ca5f92e7273a1904041803b007e0d8400d80c91316251c33192f52099032636592c90106032200dd39d010625f41f480c9273a25f4039803d008201dc2b1891d0a9a263409285371e5500563ab80e7059e4b3c0a180050ab615642cf875700ca1c840418015003601d403b8641296e116c0c585e50bfa05ac3308971131625e44d1862f0c6a419432f844b0e3a098430a418b81061a447e3866311f9050e2ad85590eae019403a8077028605ac2fe86410cc61a420b5c0170032006c03b81318ace19a43808563082a285a073c75701ce15642ad81310c82050c33185790d29050e041897107d2262a098c75700823f82073c75700e6010403a864101c64e7439680a506823f7c7eb8333122a0fa448c40e38ab643da05fc0e312c1028e052902c810702fc0518082817f0dbc041c0bf02d619049db814301ce4be413680831225039e05f80e702d64edc320801701ba238c47b86cb0dda2c6c0984143a76e0d740a1416b91f2191497c93b704da24b40a7c35d12ad050e1b0889482630ccca41887910521c3c41885e511ea1984a5a40e7a76e02fc00b890b11fe1904447801706f6238400b836725f209b448040bf8262039c05f80e700e601c403a80770fb904c69db83630c8a4be413683731225041e31f803f00820d2a076c2270dc9039e1b1810706f22272071c8a1024a245206ec8f900ca23ca041c3711139018e31e9080802f005c1bb80170526020c03188e500b6239c08380bf86e6238a041c083052623b2031c01705260ddc47b4017807600fc00b80bf00c625ac47b82691425018e05f80dd276e038c03a807306820ccc03180bf010623b406e87570261038e14988e281bb02fc14988f8817f0dbc051c07300e201d403b93b706ea175a00bc0a3002e01940398075067e02fc4d4893b01c60cbc083891f00c623cc45a803d0076029c0928e6a817f02fc07680bf002e0fa403a8073067e00fc02080dd02d6249c1038fc081bb00f401f830a817f005c1f4807500e60cfc0208293017e037447240bf802e01d4039833f007a00fc18583e900ea01cc19f8041017e244406ec32f0eae) (q (ReplayFast.packedGroup 6 0x1e523e2c11724591eae8028f67038e3bea1a5c6c10695120e0bb8bc0846f08dc3e2415982b2120a2e5c0f50f55170e0ac85ca8a8705842e1445384b2150a1f8c45307e1102e1a7840a8fbb199c883422b8dde08aa153c38d054d0e1e1c6838715c11f6e1c494f88e9b27fc4f7836b13d90196032874d1fb914a62948f2c8fb3311c46647d3a4d64bf499c932508a247ca094c16102511d163a28f1503463c323a2c1ad0e891f2e0f7827e8f8f068c6e447c5a4f208e417682928f6b3ebc79881ab1d391ece079914c8f5f3ee475081a11f151eae6ec92988f4b074c2f445c78426171a075c0df01d63b8a3a3c2bf10c90ec687a83b10e8e3c3a3cdc1af035a39c237ec6fd0342067c735441d883a0a3a3cccf57037a3f7228ac74b0a291e261e58fee874706ac7494061874601823c1c4fb268d19364f189d913a2016c4e943ff88fe19348ad848708a60ffa3bfd1ed13de0ddc52d474d9f2e0f147ec4747835639fa38bd23f06ea2d1238ac74d0c5d050e0a18f8a8bd317a47cb83cb1fb119a63348f771eaa070c7d146698cd23e040de8f468cd306e48b346038942180a303c1b71ddd18067688669036e06d475b45fb8c0217ec76581bb1e8d17ee0db81b51d79039e07385fa827f181c7bc40e781ce3e2a066c7150199041e38b813f020e43fa039cf371f72067c7c5407180e601c43a38fda8ef7068c76447799ea6071c76b46e5812602d200bc61f002d1b5e36b81a30dc91dbe93e827e8ed70d841bc837516d11d6e30c862709010c2e185827e8b2302fc500836f146513be8ab84c30b210c2e277830a8e8f0a8c7e146c38e46047436194248e8b069c7ba47439d020f24741473f87963a42396c17924e51c5e09f8f448e2b3d3478681a11cdd1bf673c81ab1e111ba61b0837915f91b960d78e7c8daf3a240d48f748c2b3d4c7d081c31ee901ce039807087a718541e9452983563a6a127c24f0a511b1e30c8629052d0a2e0178230850b0a14145862e8d870ebc0ca46bda6c602ca358c6b1035e06b473746b19e2a06c474446af865230e234dc7150d361c5a34cceab0356399a348c30d15c20e2c576468b87aa129a146c28d26c119c601883cf07c10ae615c83b28a2b0d3c362414d8a2a0532334cec503763cfa30ac3cb079a3f521e9cf9507923e6a0a6c14d07a63afc0e38f388c2703a406d8ee68c1f3b940de8eb28c173e5c77181bb1ead181e7cb81b51ead0c6e18d8eef1f4606ec7b045db8c0e176a06cc0e501b23bd22fbc0e90bed181e30381b7036a3a8a303cf0103823a9a28ac3d30a2a06fc0de8eae81c3038430380e501be398a303ce8501b23b52070c0e101d2036c73246019eee3b640e08f548bef036c77a45f184aa096c06445ef8f8e207a2f6cf031e2206ec75445e9879a0f247cf416582c205922edcea51e0e06ec77f45d58e0a40f22e5c103028d04b60b0905902590e66023839882cb05940ac8f508b87056c0b48f048b6f0b0493c45b18c8620fa242c6190c4e12122d6ce8703523dca180c0a506021b122c9c24f046116468e380308b1f1c14299432b8656089c282433186620c840af87108b1721dc0c190a50aa1153691f8a2106be27aa28acf3d1ed606ec76143d387a607140dc81c31d610f4e0a681b7036a3ad21d8c1a1033e39c213dd0111d42118480341f99dc6123c7f1401b84f6006a0a2c2eb028a296c0f7c6b1258d05161758a37028a29740f781f910ce406441741f985d628dc0a28a5d0df207bc16f83b1149e07e452943b187620bac36186b10aae465c52a864907f214521d8c2eb149646f452c414585d605142b38a4c828b1d541e982eb146e07bc177814514120ec4337856313a605545288a530dfe13340a0858b0a32101438c86b705be153452b8a590d920cbc2f18db31091162e16f88090f8e0c4c52c454d899a101c16485190bca200496d90a52232292a0a2c2ed05d60512030c227080e01820a2c29b146e15ac2b18a5313a6294406086ff02820514202840726be295a1e9c6b708cd07be17581ef146e0f4c1c8856b14b907be0f783630a9907be35b81ef070620722a6c385148d07be1c2854c82a305440f7454d871629221e9c3d307120e144e843d385d6274c1c78a36864b1b6c90d42ab87a6420a02ac17b01fa0152107c4cd0aa10836088922c80c3030432f832505561f1430994fa801b05ac3c5877b0f5e083c1068061001a02a22a2c6270c42129a2a1c5b926fa4cba2a0c16921a114f637f8a488a53080411a413f827e43fc0da81bb1d9114864dc8afe844316e4110451b899a132c5c0450d87d2206c40c87e70ff248740d882f68737294c1cd8a4085030a042d684ec8927101c24945058df20c7a27ec54f089a1544525818315dd0afe15f84970c5d13e625e913a89eb17949e544ef85da086a276c9fb09da0dc45a744ed93f6137c1bc8b9489d7050418944e38ad60eca133c4cd04cd044e362850507c6001207dc0fb014a01fc12b811304fd137e3ab87be89b70e3c170871d099a050442587c12421130e179818f06a912c636587d9105216c43878205064e0a4a257d051095640f2256c25904be0322255c5f5269d127e14982ed0461126e1fd83fd0dc61422143c0f9050e02543cd449982be150c867803e8923305c94d86c109130bcc21840dd81d21c4438680dd095d11ee305860722d5) (ReplayFast.packedGroup 6 0x7064178acd065e2b6a0dac5f9036a3b340e08f48836b06dc0da8eb28a47148c6f044ab89560dfc1c08b46922b4e1ca4f82f32285244e013801d004a09bc21847f38c8a198c9f980f90fe51f7e0c28afa8f37454c3ef467f8cea19fc9c1429d8f360a7478b49119f463ca40cf8f8081a70354a7880d2921b17fc942869492171a542ff89098cc217f2483c88d0ba6532a482c111291916b62d681af034639ea481d45308a240ac25b4543804a45142a144ef89de064401847118dda4af438847df9f4a3c5c76c8f551f621f7c7d546ab8de61aaa1a9cbbf06a52406136918c91ff3e7c0d68f2691ef4e14151479b835a069c7bb42a38f363a2c0d88f16853b068c787417391ee05ca118c29d1fba3f141518ee2818b031411842398c3e43a2062c0c5047106867c481a11d3d23f639080f727da4b9c21c48f9917623d4136948e91df3c940d68f9c91cf4594a168238905b1bb437c882c903b159440e46ab8dde31722a1c4850a161aac04a41658a860592443c8e711de300a416c6f518b51abe2988c1b11aa11c6238882d0d5d05960b2888702be3c0247bc8f71cda068478548f78356067c73d48f5817e2d4a168c38b05a122ee1b888ba91e710bc02c48f1a2ae4a2a38bc3610e2d20762b5881c91df0cbc5ee48ed97be0cbc6044471905a2ff2021c0f7008611c2236c50908da142a01ec6510079239e1948333187d238e19483331891207640e864891770d841bc8bf0903b084c47193eb11ce1cc484382130ad2238c1ba881d117523ae0ea81dd247105469e4923502a123a60cf8eaa903b23a440e48bb969a2e3c5bd8b8317121b6c37685370666273445d48e98cb65404474481d96da2df45bb8b4716f211343678537024a2072474cb8b16e22e04376909a91cf1d5c32448e59e4a3e740d58e9691c71d5c470d0d503ca48da46cc3051a1919662d0865908e519262b4864888df0de423745318a622f841978c0c8c9315ac32448d596b20f92243c4bd0c86121a45dd0530e563472298c3330a611c3616986672825192610986490e1a0de445d8847282d22ee45d88c12a020dd45c648c186ea2dfa45dd19328120e0c1d5817f295a42dc43b90a507ca52b4a04817f292e33b2386c64904260de442393fe8c9319241bc846f06e2302c5ff8be50877133421d464986f20dc460744ab97fe0dec5bf4151816e02e4992802500f20542109c56904250bee1b88bea842715ac1b08213118219246418c99191a1d5c6518fbb10321fe44018cb30c220bec3fd812507c6101c5f98a57014a47a42558c7322de32a2324c8c106c2084c324870d117631dc64a88cf9f762326196887d0e5522ee109836111821924386950118fe1d5c8438641099631948b7910918f622ec40c470d8c923214a808c748c93323c63c8649190e1d5c84384c9193e31ac366853720a621e43fc882909ce1c341f183e90bca44cc64d48c1a73a084a45dc7f910521b74a1e42138ad2084a329cd290ca63412456cea103623cda453c6c90e190b461ca82d08c931bb437b8c94842715ac1bc88ad04260d8464b8c81099a10ec6144213914e32820a7c64922f2084c0a748b58dda51b2456c3611969229e5e28d34829f19440a748a18dc64d3a44ec4d723511bf6817910882271acc08941a58dfa069204bc0b9016211ac238847d0c86025c24045298a523ea244cc271294922064408de0912b199c16993c4834b3c4474181a51ed11c4e38994ca911f223483548878a86059478944858d5a1afc5718004870f00141f18484870b0e1c1c2482f86660ca45744385958a0e1456141138d5a1b0435f81128387070c7768f5f03823dfa0e1c82f1d92070c75d41fd83fa251221ec8871d990f6621e83d8869b10f49f44121a5360d3413a81210061223630f86250d2507167bb8ed9038a3e8a443cf69038a3e6239fc3cd0e7d1de61e791a90061192e0888030837b06f43bc94548b8f192c2e3446b81f217148c6846a910b404c7b385132019220e28987de90eb3ee40d78ea090e73ee40d68f3690d71bdc37c8a3e90cb53145ad46e581f21b92431c1bb1dd12186a7791be901318ec40447cf8d9e1f3a41cca5b10722aba42fc6c92409216e30f82c68f9f1bb43e7870e8fd31fa459c484ba752289a3bfcaf115ee0fa4577476b8ed61dfa260c37713e112ee26084bb010909ae135803090930444a4a43bf90920efc1de8f9090933f4c1e48f92902f113c40b94b2908f50240f29192908b277c4f185e713c120de3229090904320dc558461d8c3a188c34a47e98fd22bf225bc665096e208487d46998d323b5a41ccc4d156520de5448a5d00b62922419c4870cee18ba418c663278920be0e281c71e8917e679d8ec103763da22eec6610bf2177230ac82f0c2906f641881bd03763bb2418cf5f037e3aea417c82f037a06d47bf482f9e8a06e47af4443888e110c2ff482d865e0ccc5ed4821a6ee129a40ec4cb2111205616c82db0109204e0cb945a9023199c1dc443b8df210ea407d07f214520363219470901318cc27642bda20a0af2158c2bb056a178a150c2b1057618ba14ecfcf053a0a8476f4805900a20240e181c51d79202676581c71e8d20167778f6103823e023ffca7b14ee29341b58a3a87470e8c78e47e38fc63b4c7a781c11edd1f8e3f18ec703763d023f1c1b7036a3ae23efc845001e))) (q (q (ReplayFast.packedGroup 6 0x4332863f25864c843718a1509424d2c930868a8b3349840ca44e58bb61394300459380021914a04820723250b5616582d50469163653787b714c5153652887b714b91516378832f02822f2419144fd8ace158c27e4523871e0c4a290d1230daa1b445188aa306ee468c4ff450d8ac644944ed44fd94be53a453144db8306083c1f28553089a32e2248c183041e0f942a9844d197a15846694485a0d2083a241cd4319be11342a9832d10fa11ee9008c5e88d33db47b884611ced034e8e980d30bf51196a4d84fc88b30444a4f444783061482215c3631495105e3b282e688030ddc50142bda0ae000407882bc87ff0e3c81443e9947a0dac52743cd8d4e29221dec9cf06e627921d8c6ed0dee2c7a1d2c6ed0e1d0e666a194151a350e1e1d889112672071218bc3b126720c5a1a6c7db0716274a1a5c37928150cf6a698a4e86630c14544432b94be298c1a38a68862f17ec0a9942f02a907161c181c483c3238c47640c58b260312089c59311cd022e1708112805300a404541198232078215cc7170a990a0e322834a85031bb4355424b88d20d320fec28303f904f6379833081cb0394a394113874a0caa085c6ff09b50416392849081cb182423d408b80461162043c6fb0ba1019e2128398800f446c1ff40058c6a1432000c007000a0f8c0008e5b0496019c25e875a80cf00140338007020a35840458087000e1ae408980672736371c0d487a88117001c72986b90226019c0028d9709ca04f4043c461184a3932000c007000a0f8c04580870eb60002045c0670b32165c2238c528003019c00380050d72044c729842b020a35840438e4d08c2039425987f10fde1f54866810b00024d146cb808b2736371a085c007020a358435c811300ce042c9cd81a91b8d042e0038d610362365a043c08700cd041600280071ca610ac35c81130d5a51f403386290d82172c9548d971b8e139408281a7182e1e3453f8a85150e293c3db8189021615ac4ec4067800e1ab4a3e80670497001c2c08e5c827b168c2d28cc280cf019c0038de1027a1a3419e413d80ce1d54085813d049601f40408007000a0f8c3ad8de11ca605a435c811305024bcc93986270eed0a0600380051b2e1394140424b8d661b0435c85a50b4e1ab488a8561082d04f615c8007000a0f8c3ad8de11ca610ac35c81130d661afc2d192f31b5e32b42998317027a092a19ec3cd1c2504f6324813c862f333465f8d011a0a46b467f42b9800a001c72980670eaa042c35c81130c4218646cb84e505721a4c0038e451c9a00141f1875b050203c407b8d7d0a8a148c2478a708573001c72980051b2e13941f1875b0d72044c57c82818b4a0a045308a7f150e203c5414281800e2204938852284972a341f48a62827b001c6f087ad035e08346b0410d897215d2033ce5d000f001c037857b0af2314a003c579000e1634310861900ce2ed434740678c4218649414007800e1d5c00386190d5a1cba01cd2910191001e2be857b000e0e1c01c855f090a019c34a8b970d820a045d18081203e02de948829280cf1b1c9588e2f0796379a01cc6290d82305c3b580070072019c31486c1182e1a541c39305016e0acc086856b03da24ac085410d85720ef205bc4010266157a033c6290d82305c9588918807324b4003c57b000d00de3748038800f00dc2418006807327941b189d2800f00dc31086c10b4618642d48695248603dc00382930d1e2e8c0408039027a04dc2ab8025261d001e01b869501ee05dc05b82f50b4616a492186bd000e18a449385a5007209dc086891c8073188430c94870aae2eb201bc6290d82168c2d48037062e246c60b803924860a3c42092f10093055c5104039929a188430c8930806f248c4938005007218a42d186190b4a16a40038935067a24dc344924308ca4e2422e827712724bc487680490496019c3fa84b31c0200dc6f749398d82168c2d49243051e0ce249bcc6d25da253219ec6210b4618642d4869524864e2434782770d820a3c0038923124e18a42d285a9067a0434978891c926b18a4360891b182e15ec24286210d82168c30c85a90d2a490c14789350d1e0cf65d18081067924d6360828f25e228845138a1f00b628c219ec25d067924ce23084b292634ab4349492d870e24b234ac6210c321a52496c4850abd24ae1688e38808b01ac022424b9256092c1218dfa925738ac1208e06877b4c2c6eb83bd1ba90a0600285a31cc235941408df68eef00146f08e4d1b8e35846d784610eed24a6552836314a9150e296815289072e1c90140b7a56205dc00283e30c421afc3148619090604f407b85430aae0a4405b491d9bee00dc70446bd99822472313c00507c6189c35c811328521af2493c005085210ac7254923a602439a490c39114791eb63d68de0923f0964149491d9bbe057c6cf40498092011c6d1491ba5d230cc6db42138aca084a48cc6c70ed50a369e493810519245e00f806b0271243607b804308711f1e3e38de28e87190495f473f8e7e1d0a483c19724de3eb20f5c1eb02d92236331890c9093532c483934b111900fe3ca803e8c3b1874a6544a18942199424e93770d29149e2978527052919d633a8a42905f18fc82845c98c7e190c2da85c90bfd06860d08fb48c571894315861f109107160e281bf03723b2a38ac72506a21c522fcc20d10e5) (ReplayFast.packedGroup 6 0x426428080a3056e4cbc92883fd0b760db434740618abe01842b580610ac600bc064819701a5032601780610ace45d42bd84ff09e2140413c834d054500e60008663052a0bac3a593db232603241ab92250c3e08e4347941b0a0600e213cc6630e0240fc2ee85e30eca472a064c2eb213209e42ff868f0be218fc10d83fd24a2032213cc5030145099e333933080c30184017855f01a715ec280829c80c313bc2bd8061005e157c280819701a622541dd91930672070447f40d389de01842e3405f8aea034c02f40618abe06cc03081970af600bc280876b112a0ee41c340618abe15ec0d9802f0a020de4133856100c209e413b88950c420bfa13cc1b311ea4eac04182b7014609e412b84530cce504410d4279905a172c13c8b91179a314442c8d3084f3060c2d240618ac20f8c69b8cfd0ba20182133c4ff09e214042bd81b30aea034c18b805f80be426495985ff0e26043c48a40d380021c9431f92c3094240ac38394cb0d8a18b4178848880c33384030863d173501866708d371736124422680a70fc900be06985630ad6159c030802f153a2a4c4f28a79099a53a40e4c8190f86200c5238663071e1bfc0a08519080e2aac3808545155d00be03080d30ad600bc4ea806793c615ac28689dc805f018406985670ac600bc53284fd14c6297c40c84cd0f86200c51c8663071e1bfc0a08519080e29a4380854514d500be03080d30eaa157c2b385630c72021c01781870ed622540338a9114b2099c50c40678d9244ac96c912510de1a8c5288311142100be043802f15162a6c52086f10d920e3c1978141225621b43e1880310520c8419191f50d4a088c2f285190f9a101c54c402f810e112c33180670e024b0c3b28417005e07241bb912513ed072638c862913fe1f2455140678c72138484b82e70726197c06081c90d9244ac96c912510de21b435288ab151e28fc3f587c310520c4c30494a7017a019c86e41c99522124c5544087876a29da030c0d30ace15ac2b1837900c2335c5848cd109b6060c40f879f03e60ffc618406186f2034c3aa855f0ace15ac2b1806116422ce45948b1129d2113440d8835010e2cd40e4836115f907269618b310e022ca438e8b110cc61d940178ac904f22afa043c61110a5018600080d306f21d542af85670ad6158c39181f300c2065c04384690fe61daa043c183254a3282030d0970cc60184380802f27fe0dd44608265168101869eb86630e460abc0e48d1f19e234c46288bcd0cae101c113806129861a9404341c9800207cc26d818306ea207c3cf81c910ca1914826910d0b264f1c9e98f6885ff180469a4113837e3d62017c0010c8a413417f8113005e009c22d434d8002198c391890d087201f403d888c855f0ce4391866324c2164c9259251212e503c2ff825f11190a3600087230a2909962ed84da83ff278c8c38a7683b729d4520865b055d061e1b18a5281db03b4285863910be0e6c1b1854c82fb0d8c52e40ed94d62a6c83f8bbd1489034e2af84e1051a15ec0be85110aca13542b080ed156629b454e8aaf13ca29e422686ed039a296c8c58397214e21ec43c946b03fe1fac41486a30d4a134c268817f030e076c50088952812286c51980d32372529c19993cb203a440c21784050bca1e3435485330bfe210479341dba31621e441487c310f60e5c45f88c303b609943ac8a47101627a48fa813d26b9073695285d9039903b6076816303d710c41a6885f0c7210aa076c401086207ac44a82e7189e22d442f8879298e18e43e192c3234629a451c80ed144507ae22b81ea88032ac45378a9f0d9218e4226872910ce42f42a9817f08025024181417d851a05f4559832b94da2a7454984cd089a153c196887d177a291a0bec28d0abe15ec0be81630a4215a4195452182c60d34290885f0c72142a290ca6b15361484548450b8b1a299222bc63b0c7227c20bec28d0abe15ec0be85690c4e0cae19594c708621b241da84570e5110c65358a9b215e29da195c63f258644d42f284310d920ed4195912b08af419c395443195222aa41a38a76876b29d4539912514bd0a0e8928a9482fb0004392828d0abe15ec2ba86650c324eac0be94c703d619141368283278a10c41da825524c208720f5c0bf24c20bac0f5885f0706241c1aa41eb86ee27fa0bec00127561994392863f25864c84371817d21e612842f285a9272616642d182eb0822115c1aa850b070607ac3a085fb13c1186639286188c5329ac54d91191521189e1bb83731406211c51a461986ee0dcc5018a3524c2164a0b3c16714050a3614684ef8aca1922241d15709dd0a36000855f090600dc1a585c70e4a4eac93094092326191413693f121320eec1b68431051a0aca241c3790abe0dc41ba8619090618861cb81f30af6462c7d18877214a188444a83ba8c432e4483b8b728c3300040b18c1d173649848c9864507760db4a7946118bca179c4508b308c131bbc19a85eb0e1d120e69a8183090516962e583e5065a21f48fe85a48c03060c67d8bd307ca176e8da81988ba3124440f879f033222545eb45cb99e232ec5db8183089a479c8fe41238a6e184409181728b8f0de4a01459980024e7c31f86e3142a4e0c2cc45a98002191439289130cca413413686e30b8e0f541e781050222142a2d3ccb106d22e622d2d18b17a50c6e855831a8b47)) (q (ReplayFast.packedGroup 6 0x13ca0ccc001060d063e000937a830f000414a4095800202520bec00126750476000811c82cf000433d411b8002046a0b2c001253d058e000830882a30004205412d80024112076c0011f4d0376000904c80870004103403b800218ba017c0010d89005e01785570076005c54e8a7f0086158c545856b13ba290454d91d9100e50d2021ca9f030e010c433901901ba27742b481da81bb461c8608a750ac22a2a021c377232e27e454b8373042e28aa00bc03b005e155c00b8043150e159c53c8fbb1032200c2b18a930ad627945438a4723762aba021c0170ad600bc2ab803b002e03b42b38563025a1b4c26580430a1e4b647dd831510ae18c440c87f9006e24a41b180dd001650f452840ed802e00ec01785670ad61d542ab856302a2143c3dd880110ae03b418786050cc614eca0985e5059a425c17382a913c640544ed41518ac627645388a7d29d2206419687c310e2465c1bb8a3d150227d490a8217144d03b65398a7713ae476451d40dd95222e9c52c40438da6293453989d7137e28ea00bc03b005e155c06e8a87002e296c55984cb0d42010c4f240178e4a155c5438ab3155e005c4678a7881bb00bc01d80dd01da132c8c28c370a1e2a4443b85610aca07fa00bc57b0aae15a42b0801681db155c076812d86c6293a076c55701d9043e97086d50da2289c5408377042e27d2076ca850f6e29f42b08a7121520ddc1b9863313ea289c10b8a8081bb00ec0be802f0aae00ec1988a890e4a2ac4287880110ae03742b08a7b062a0c3c553863b1406085c18140dd9512232c4638a95002e14dc28b87fb202a4f840d98fb5201e056c21383351659021e1f48a84808715a42b2810e802f00043218575010e11449bd866521f612dc96180430b7a005a043c0010c8615d44818665008643ea030d45b190d00ee01d856b010e00ec39b802f0aae0de468583051652342c2b180611a3d021e01d802f0aae021c1bc856b1632159c2b18b111f7620644148b2116322baca1a8b38810f00ec01783790aae060c0d980ed032e07cc7b985630ace194c06e881f0f3e021c1ff853718bd03b63aa80010aae060c0d987230ace158c06e881f0f3e03b433783ad244a09c49ed861b0c8614ec9c18253211d03b60c181f301da06645e383ff175503b667683ff26d9021e68283ff188100ee1bc80ed007613bc594403b805e0de40768087007607cc1cb8d350aae342c366856119e2461c2bd8879105206cc69a8fa318a20db41ce91f481db0de4043803b005e155c07685570306158406e832d10fa462c23d40ed89de1584070cb3901c2232458840e196323eec58840dd87ca47c467240bd964e1d7458a40bb83061542043c03b005e155c1bc8d371a362b9c2778561167633f40c181f31f76207c3cf8371183a482400080a509de2cec69b856119fa060c39282eb208a2cec0f98c63071e072c05d8fb0807700bc2bd803a80bf0de4573403b8c92155c01d837900be342c68f8b2900c3518469a405f86f215d4246845d00be2ce458c83b111ba236c59084cb0a6e1b345d48fb5201e215406e405f86f215d4228818300be021c682806123e1021e1078061865a21f48c5405f8002060c694949917a6299c44a85a6807719242ab83790732449c59d403980021c948c9927f077500be2af803b0ac600bc01d806100721d542b5856700be2a745498a5b13ca4a9453c84cd0392083a02fc4ff09e2017c033c36314a1017e2b391750cc6017c380861b207e178c100905b10621daa02fc5670ad6017c2159125030d017e53b805f13c500e601d8755005e13fc2788501007601842b5856722ea09e401c8a9d15262abc53c89e5148e2aac26680bd29d100e62b3917504f215ac033803906e628a2033c56b0ace021c8ba84e100ce299427e8a6b13aa28e453484cd017b206437891d480cf15ac033805f0d921bc4892912b1162290454c886f10da050432b84070fd620d440185cd2016402479780bd0a3217ac267932880bf2a6c3148aa9148a133440c86fb23a900ee01d855e80b30e54957403b80c200ec02f8058819328e41b58a6a80bf15842b2816303d62a745578a5b14f2279437681cc80b300ec0308bcb01da29b454e8a93155e296c266838b221240bc90c403b80c200ec270805f0a2215842b282490146032453688c3117e2a745578a7913ca291c32d9033074e21ec43c946b0fd61f0c414869d0d4a02f419789e923ea04f418f843300b1032602f82490aca15842188c5710be18e422b940901c1017e064832b019221ac02f88770e7a1ce41c1865d28020b9a070c3731445028e37686f914890166121805880bf21a48528629237a142a01dc02f0a0201842bd805f0ad215940f29175007606440c7848311e20fcc051826d0c8a4c449c6821d04aa17fa051c0a3017e059a01dc1df02ca078c0f281b309c20bd4423815101c203243cd81f5025a1e847998f291e5e3ab43be83950075059e54e810f952629e421d8a468147059c559405f8af60184051805f0672092462b87891f45017e000802f00c2028c84c857b02fe1c9427f84f1069e0d4436286eb00be1584297870527020ce41b6862f0c7e17242da810f0d5e1fb44228ffe81932a545598a6f153e449455840a3a13215ec01785010192028a124c4011565028e0518fad265e034e30f86250d1d019612480648193) (ReplayFast.packedGroup 6 0x506c4a280b681cb030415240bd8b3e1b6408540ab912a072c24b907881231bcc907406180c215ac043c08700c2005c0488a9f148202ac3ab84df1456238409240bb89be2072055ca5306d62a6a043c0610ad6021a04ec09d0075021e00b855b00c2024405d85591042021c2b480a3017a02ac3ff40c99462538c50f40bd8192292a05dc0170eae005c26f80910ab6156405d80a3017a29845118a3909961b6c17080e4817b005c030809111c2137c2ac884b014619045f1832d10fa520c17183ab04e21d8205dc4df0ab20d62048c061103a137c00b4061802e156405d812300c20bdc52940618246005c05d8559017a0d8400b80910176065c390855b0ea61904183812300c2158c6478c9f0a6e16b2030c7530ab20182091c0bb002e156c2ac81230572048c00b80bb0ab2193400b80910176048c2ad85590342062410741a18246005c04880bb0ac615645278a5117c620644018a59237628da091c0170e42156c0488753017619041838563032e1564091820b16062c140d08b068417156c2ac818303e63dcc1b085630415048e00b87210ab602443a980bb0c820c1c0cb83610ac6099418b8af315f6048c38487f6862f158c3a9818327f20dd440c87f906e20c940918316864b2d84a5f8be8862f2fbca5f8b6684cb158c3a9855b0ab22bc41ba8b5f0af2159c44a8c7504ca2eba183c663060e521a17bca7f0ee22a6a15cca61149628e402d8a6a83130d74a28835f1032207c3e1879f071206243a9856305ee52fc50f82b914510bde1c4818913da27dc15cc2e502821bfc90583fe841f293c3a98563041e52fc192420b98ce31bc29b8c688177005c04887530ab61564195820b0572158c05d831706560bdc1ba8aba85ef0cac3208663290e082c17b837117ed0bde195820b06e207cc5a68be1173a301c16780a7028239cc2f98e808177005c04887530ab2156c195820b01760bdc4e5836f139d0bde00b80910176158c3a985590ab60cac105820f09960bdc5118a3914c61b6c90a810b23ba1f0217bc0170ab2156c04887530656082c2b180bb05720b8c10782f706de27b44fb92150bde2f8a17bc9eb17c6206c2b387bd241a2892107ca61144e28f453e84cd242a17bc88440bb802e02443a9855b0ab2083c1ba80ba841f158c3a9832b04160bdc1ba8183067a207c9fc820f16e10cf60f981830f3e0dc45a183ff16950bde1ba81f303061c745b78b4916ae146c9fa8b850672221c40c8dd303390ae63a9909681770cac10583711569024600b8757012202ec17b8a5307320ae217bc017012202ec3ab855b0ab20ae413b94bf05ee274c17dc35d139d0bde17d8189069a0cf48f8832d10fa0d7417b434d86ba535215cc6410eae47dc15c432586be27d217dca5d1496293c3ed8be3065a21f490c8a5881771d5c05d82fb15ea0e1c57a836915750bee05d81970eae0c941a694bf05f606041d0875703e63dac1dc857911290d362ad875701760c94409864118d62d8c1cb81f3014e3a2c7d18811290d0c96651832504ee0d9ca3a432586d22e4a05dc7570ab6156405d834d297e0d843ab837b09962b3c192881908c90c963fc8325206a1dfa1bdcaf106ce2b521a6c6410eae47dc38b40bb832e1d5ca2f4091802e1d5c2ad855909be0cac1cd80bb01220c5e515812586de27e2048c7570656137c092834d13aa273c4e58be310362064196882b105221f404889df13c60ccc46790a3062e275ca3d89e0869b1d5c195812509be0d34511836f13e10d3626584df17c60cb443e82f70db60d348c58a44869b0b848e742f7a31628c2092c4df109502ee00b80bb0ab61d5c195837109be0d3205dc01707360e7426f86410eae156c265812501762b4458386ed119e2ea4580885509ea438a05dc4cb09be02ec196887d06e2462c5fc41258736156c3ab832b09be0ec409280a706f61d5c56d88cf15a652dc33288fd0ac23a7c29b8ad6824b1d5c55a812517c620643fc82f7206a13b21d8c44d09961d5c19584df0176206c19687e710fa0ec4031903506e2462c60943b1899602ec196887d06e2462c5a8439d802e156c3ab832b09be15641ce8b6f06f62fd21cec0170ab61d5c19584df0ab20e74600837b17050e7600b855b0eae0cac26f8559073a2b541b78ab6873b113426f81830aa60cb443e839d06f6462c5c2439d86ea2d221cdc55b09be15641ac87570656137c9f54399a97e53221c3d4bf06ba2b621acca89079a2ac2105d3ab04150d361ba8b4c86574eac327826d246e4fc418e807b04aa2c3a105d035041648a2191c1830fbd0a7647b829c8643286c1b18a0885872a4451f8a7d00b62942033c0671525068629b81a084f3447c1618278862f276c4ec93e113c5005e2bc8016830b060c0c28afc80030004293431580021c52189c00112190c460008674861f000433f43098002240a183c0010fe50c0e000862a812f000404b430180020c0217fc00110c10a16000828485e3000423542e7800220da150c00105410afe0008832855f000499e42ab80021d1a154c0010c050a8e000944a852b0004361428780020aaa13cc001057d03ee00080fa84a700041434249800211f2065c0010195081e0008a66840300041ac404b8002012a0ffc001087107ae000937683c70004a7941df80021f720edc001124907360009382839700049d141c98002)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2410d855d03c60f4c39f85f5114609bc45c863d08be0a9a028c0a501c62314035801f004201b43e582930272086c09586470a0216fa003c0030e9201b4035833f117a000c07188c500d217a416e83ad0e861cc444f80a500b5000e003801f003a000c0cd80508007001c44f806b00d2014c02681f70ad6161c2c48569119a22941c590012006123c0014051809a013c0a6949d1111001e074888901c62314034801d00de01442c485870afa23ac2b2915b016222cc45788b7000e4e7445188a922de22f2028c0e9111252740bf88b3117a15ac46686ed00a22354452405180a201dc2b7826f293222ba074c04d009e06cc07480eb029903a6035806903ed038e07488cd00d601a407181f70b12226c45e806b00da077419f8bce81c7038c44485650ad222bc45288b3099a03a446686f70e32014c028889b020622e42f086610bc617942fa88bd0d6e22dc395859f0c66075c11488968207226c07488cd00d6014c0368407068a224c45e87d9067e0eac19783911fd903ae0d990fc81c706cc87e80e9119a0134027814d0706038c45c8103117a215480c921881c70134027814d070603a4466806b00a6007c37a80eb115e22cc8bf85fb115216042bd80e3235e0d8c1bb8137113e5024445410380a601442f085e5117a1b248fa889a81d714440d980e9119a15d43ce88a30c72217c45e40e980d601a4029801f003a0134027871f1172158c457856b111207dc2b388a5032a101c3f140d98bea1f32067c32f0652001205ac0f90169023e0ab808e818f19742b6408f811e22ec52d408f91760dcc1b18a20800b42ec04790a118321ccc0678bef018e2b6c518818101b2304c8508c192176023c606833b0ab6300c5fc800527f103668508c19217640d206bc2a31cfd033e85c8a31103a42ec15c837516a1021e2be8577010d031e40e8a30804b115401281a1015e0afa056c5891ff902a61cb8c2a81133e8c3038f80808b173c9cc8a2e8023206c43d87d08007000c775806b00da0cfa001c051009e3af417b80890152000c75685c30f221e1c0b580111cd206ac77d857d1db1004605480031d5a013c75e808900a20bdc2e18edf0f2e1ec4035806900da01bc5dc827704123b6c14480ce8007031c0448051009e0bdc76f82411d7a05740298ef300d20074004891701661384056845d008a1e5c3eb81470292000c00881b30eda0fac61a8ef11db24d6c2fb4045808a245c034801d018e02cc035806f00da2ee481382770152014476f80210f62082476d9243019f0f2400640c78112014402782f71dbe090475e80531de601ac03480091cd200cc48b84e1015a031c06780d90112014402782f71d7a0574035806903ee165c0d98ef91dfa0522067c15d21961e549ac8148818f0f2c76c40ad8842109477884fb1df102a605482f91d5902a617a80448113013c75e80531de6144c77c85771df500f61208319031900367f4803d001a3d5c02785350afa0182023c1170126073c0ca401b822e073c8d2400d9fd200342bc8fe4801b02247f3842f008e3b8c00d83591f2e00347f4806100a6245c7f184e10a264a7482340898aee3fa2023c3591fd20134092401b86b23e5c0748fe902b6003470d8e171e3a040c00d8e93074607d498d87a10f461e9c3be878f219a1e1c3f089911bea05ac26486ff05c21b6c3b987750fee011c771804d00c214d427384291265011e81282c5267e022422f8463206e02a200dcfe9003600f62bb8fe680373c741ac8f9701d200347f48e1d0a6a10bc00d8f7902fa018477180531fc607e4441401b8a6a3c7408180e9001a4d540cf87a10f264c6c3be85110a2630547f1931922ea3b8c075848d265500360f88e1d0366031c09f860b001a059422c83a2801b035c0f880c70c163d5c09f938f1fca0d9c0d98099019e1e640b083651d26527c84c810102223c7400d8221007a3fac094878b06be11742308fe1265e003200dc1f1018e04fc3058f571fd2527c0888f1d020206cc9cf819706ca3a4c06b8369271e3f941b38099019e011c0b090cb29561e2c270816b05ea0dbc17e80ad1f7e117412b82190656157a006c2211fd608ec7498fbf00360bf411e800d1f8a16ac160828b256500f61108feb1e3a040c74984e1007a049c3c5835f08ba11841238fe11f7e006c22084030b560032123c45d08c249947f04221848e090c1108fbe807b08ec78e82fd1f7e00f47f58243044316dc7e2403d9e3a0bf47df82f509c20a6460a85b9044200f49324365818e07c41b2860a86d3387401981651d250d9e217842308523f9c7f18fe1094614748ba40d783e217a2063c1f1018e013c0308fe8818f06cc06340cf81ae03a4067849d1fc905860ad81611eae474c78e4365836638740b2435f8fc212ca1acc57d1fd10d364318f5a867b0eec1b682c6850b190c228866521f6025414291be821f2a2453e810f14fd0c5e337874e860f07340ca42f79dbe0c6475e409182820242171c7570573421c19540178afa15dc00b411b82360552152c6df256903560e99408813b465404e80d480b70a9402d8a1f06ca27b2152ca2706ca27d2137ca0906c6208a135c81d09be13ba132c6f721161334830420f90d614f454a420b8c860bfc11941a184de09aa007c0df091e003a0c4c9b914ba111c65141258aee0182091c0a52769037632280dc816f) (ReplayFast.packedGroup 6 0x28cc0728a2303b60122072c0051456006451a86ed0d921edc8958a2910ce40648c18565024902e64f58665097202e41bb8a32817351f43208757087e4e7436e80b9257609ec51140198eaa00640d98168803328ac00c8567144900662b18a2903de28cc24681ed144e001436481252246288c331855728264b6c16685e5059228bca6887010032186c51683830c6607c427c93df02ea141c1f183ef22ea16bc0eb82b1104a088c13787b901c907c62a58377024e27aa0f6c1251f76206440180050ac607b451441ef824a158c514939d087e00142668a271446442440c880303db476450f4045808a287a0f5c37306ba002c39a8a5a83cf1d5429d41dd8eaa504a0ebc5e32742177a05cc5c527da02e4a4385ff00fa01ec48441cf8d060a820dfc68305fd06e6077877a81e3129407841a5875e06920d8c81d069504be392812e81cf039c30a41ab8c5a2122090c351024103c607882a88353094c17841a79e6e0be47fe41a583aa488a04bd18d012d06361858139005625140c641a18c7e07aca2c41898f8e162472f40ef81de4c940d09239034a05943e987231b9238d40c483970dd1069607781a1264a48e410941a181de07b48208164833705e43c140ef83361b5c0ba80ee833f06a4750419b8336067c0d48e6e833f069c0cdcf0d036239f20c9d24f03ed003e211800e831b0bbc149418582ea01320c1c43d037206fc7604173830e0eda0b4c56b0249056e9ab816902b6431a033c067273a0b0a09fc4c3027d0506322854b0a921654093869282334e7408c412f89b20bcc01740cf819e29140678333143d046626f8119103a289c3ab88e1274d046608c82e310950466171837502e5035ea0d93de814f448c52940638eaa018c04392ce80c7029c03184cd08ba15ac06b8c2915fa296c0c28465103e1e7c09740d780c644940318c270ace15ac57d8141193e32c463f94e9065a21c4288819714b20c8c8958f470daa046485040a788f23282031c18d0ac6325c031939d1909018e2b18c8f0ad62bcc337872314a2065c031827706e20c92031ca510996060c9fa881b0fce113422e8b61014e018c648864701ad06362b1837914a105b60b691b702aa054c19b85090a0e00b404091b08303162c9e6417d846e40f41348291209e093c091417396920dc44fa40f381e60aaa02ac23900aa1ff20b5c663029d058633180dc82bb199c9e082eb014a09c4392864501ba0b4c15993ad231201440359337005e17541634157a00a0f0c7fe41518a8e05442b18a8882a3151c54285350dda24840a8815710aa406439e41578dda40744538a2709be2a1a0a8c54712422a1437685350bca054483e815710f22a1c414901d09be289a0abc547150a1b242f281510a6a0ba438841518caa196c541841314e104960ab89e5024a279c0a8886720322ef44e8415789be273c0ab836f1395055e17189d309be0bea0a8c72706ee465c4e589df02a2085c01b41518e4e0ef20a7d1932812029439186450293073414a41258eaa007e0928149077a007c01b414993aa053c4f1812513ca1b240a4414f8ac6276a0a4d12313b904963a8939d210e27644ee89d5043e40d44ef40878afa0492001c003010d00960018024828f000c0a740178006005a092c003024901860018060827f000c241405580060152090c003024104ae00187788253000c25d412780062052082c0030839040e001867081d7000c14340e980060412071c00318b103660018434819b000c21640c58006107a05dc003264502c60018418813f000c20a40858006104203bc003081901be001815080db000c204406b80060fb2034c00307b9016e00183da80a3000c1ea404f80060f3a018c00300610136001808480471d5400fc00305d6029432186630e46008c00f85710e06080420784dd060d008e3319412803f000c17594490cc6190c00f929b2812305c062941b016e18b494880d90526095416e84bb141a140c347401f803e1c8c3318643039a02943a58294803f198c4289223013e3f2c35a91570c36464c17594490e46008c2b9801e8047027c8c991bf22ae0bac3218309003f000c05b941b07ee4a4420d827f07e2192a00ec29d10e5000e00e83790005007600e8003003e0d844ac401f803e016c87e401f803a000c1b8892f28120dd447d401d800601ac034801f003a008c026804f00de014402d81f7032601b49ce855b122e02cc1fd807711a219ac4a484e502e501de1b0800280db007c028801d00b6064c034806b03ee000c9ce89170e89016e135800280a7198c01d4051800602ec02880a50e86007c00e819524790146034801d004601bc3ab939d210e02cc1fd90fd00da01ac1a0801f000604dc03481f7009a013c0d280cd0382221c272857702e500f637b946e8043057401e400784c61962001c06b00d2001c0fb81dd0005001e001838301c62314390806b00d2014c010806d00de226c003864f00b640d490394bf063a1ccc45b86a9117a175c067805105c209bc0f383d71171016e0718757118901461348291052e0aec189400780d601b419f8051000e226c0018069009a013c03685e905ba22f43ec832f07561fb44444051911601ac034806d00de01441b785d680a301b403580e3118a0cfc00387d90c82233438d8069003a02c4445889b003e00840f787cb00a2048c09c86870ce6)) (q (ReplayFast.packedGroup 6 0x7140178725014a03b40cd817906224d3c02980150051014e16b82db016d00be1758725014a03b4088862d04ea09cc44c80d3006201f498f84d7020600bc2e9841b0ad249ba025c041009e0bac0e2801f0e4a0d5460b804b24fa0a4c0fe92c30a3e1d2c383404f80820bac13f81c524f90106024801f809e007c020810c809f1614175807500ee1ff4222804f01fa015422480530525013e03a80770b0a1ff4222827304da09d43df801f008215fc17580a50e4a17a492580e304be0a3c10d925f0b721c1c017804f00c209aca3b805a80eb0bac1a9405384b2061200fc7550ad6007c03a805302221d2c4834053803e014c3a5919280a7007c175827f2496512403a87b300a61c0411b8023014a1d0c372940f0e96021c03886b1064101d600f82eb0e960d52029c2eb034a01d4224401f85d6008c2bf80a50e4a00bc00f8085013e135c7d683af012e02d402981670b9202c407e936f0afa141a05ac495270102c639282eb00460294017801f010a027c7d680410cc601b4a2480970dca1d0c058808710ea0d0c20b837d059e27dc50089ff224a27e2058c72505d6007c052812f005e021404f8fad0cc6025c02186850019025e05286630d02052200fc725014a0bac017866300460f6400f83af23263eb48e691570e9e03ec0ec861f0d0e477a00fc725014a0bac0178041003e187c90b8c1680ff086c091401f80820294392807f003e05c4157401f814a008c043872505d600bc02086630e4a12e43aa846704f2442c2c3831500a6037413a80b50dae041c00f407f8e4a0294175802f00820adc08a83df00a601dc3aa85870bd101062b1804080db0bac05280dd00d6084425482028083025c1758041182e01b4392807f02ce4ebca47821501f204a4938407f80fe025c1758041182e3eb4036862301620adc088815d112102c62e0833e812f01b4175807f01e603fc04b829302464a4412f94ae812f01fc07980ff05d6010460b806d271e3eb41dd836d0e4a025c34b903d058e071406240979f5a0eec1b682eb014a092c25782c701620714948809681ff1c94020816705d6305c7d6836d077600ec9c780c903b6077409140f385d601041a9407f85d601041a9872500821a04346867705d63eb403680f3018a076c5e140418aca09c41dd856500da0bac8e680c5120e0444020825704fd01de17580ff038a2262036c2eb014a01fc03c858503ce18b413a827300da01dc3828169029604fc09188990ffa140c0c9817703ae04820c9c26d037d04fe17580a500da1c1413a827300ee09c4136862d027e07bc149819303d907be382862d00f201fc0529255281e07b63fe850303af14ac1f0416983ce09c4136858500f215fc0f681d702ee05eca07890100c21ac40b441d783ce09c4175826d0b0a0adc149817503ad07b684981e785d60d4ca7682eb182e161403f872527ce048c0ee8667271e0b1c3428167039a426411641dd85d6305c7d680a50e4a0ad40fd903d24be1c1410d811d02b9040e09984fb0205076e128824d0525075e0c985e8838b096c23b41bf85d60a4c1d581930f4a305c175829303260adc3fe8259018a05d42f4419381fe283a0c6c1650bf501661378059071a29220b4d15727820bac137843709d208c2044c1c5011101ce8e9807282330dc4002410f904e456207bc5c70249039609281b1030e00da05fc17b017d033e40e8018817720749f192f701764f7c47c40c98c2e216a05fc81d032502e678d8f19053e3aaa04bd34f0319014e391805280b7043c543404980c21672022c0451406155c2b3804907f2016a024c557008a280c024805b8cc61c8c5f681dd01ee025a024c557008a280c1528a010cc60fd425e87550ac607740f3917504ba17f438085e30c364144158916d017e492c24f4045808a157450040458aae011427683f90b6227cc4ff86ed29a227f489485e50d921cac1a3887913ee20a426a9178808b1d342ab804513e616c41fa83ef07c607a4a2b866508a227fc37685ab0c861c94103803b0092025404b826f04e6027c0df807b0cba00c439c880d05e621ec2f285fd0ba620ac01791590dbe18cc500404593fe16ac2cf8643008a1c742ab844f0cb6016c25e939d090228041f188090e5621ec415883d22b209842f389fd0cc200ec392876a80b718b405c865b008a113c4ff86cb0dda16ac2cf871d273a2804404872b10f621e443b883d214a016c4fb84cd140a21341a482df182e27ba02dc4550c5a155c27081510e9a016c60b40b9808a113c4ff84e102fe02e422a939d14021cac43b90a5140a15544fb84c702a203242b281948193044423680a5017d02e64ff86cb0b56190c2ab84bd273a121c2408a0126ca0f8c404872b00f621ec41585b3017e08141b18145024501261429456808b01149ce8a9c808b0ddc4fc4019802202e45104011800a0114008826f0092289400c8a350dda524443c8829019228cc364866706ee27ac1698b550bca033c38740c9887e011600c8a35000a1bb40248a231456289432d90af213628cc9ce8a26802301245128a2b003228d40648a33002242bc5114011945601245128019146a03245198011215220d43198a2d000a233c3958a2710f244a4a6888290bca0112064c019146a0e540248a25145642c443b90a51f760462024c0190006012205cc0190191012605c866525ca) (ReplayFast.packedGroup 6 0xa201fc03f153d03ee2c48884807f0de401f40d581aa464a07cc271232903de0d991d3037901f603e900480f701ec2c840f580f603da02dc07b00b5023e03d808e81e701ec41c40e180f60382076c07b036100de03d803681cb01ec47a40e380f61fa206fc07b117d034e03d8b20819301ec57540c580f62aba061c07b167102ee03d8a9c816f01ec50040b580f6291a054c07b1525028603d8a5a812f01ec543409380f62aaa046c07b14f1021603d8a6c80eb01ec461406d80f62ca202fc07b1631017603d8b3a808b01ec559404180f62cd201fc07b1a6d00d603d8adc806701ec584402980f631c2010c07b1681005e03d8abe801f01ec598400980f62a92000c07b0aca0004042807b001e15940048197073e05fc0008563089e02342a9802111922cea007c07b0aca00240cb839f02fe00042b08b0b011a2c42004c07b0052000400485850b12160400b80ef1dae3ebc7d98f75085e003c7a9852d00663ea2007c07b005200242c480170b0a3ebc2c08fb3085e03bc76b80df1eea159404b80010a22057c007810917ce1e147d484990f2a138429585250e8a06647ce870b048a3edc7c78163060204ea014c07b000200242c285890b02005c2b28511034606e43a28f851f0e474c7a2800f1f0614ac29280e4801f003c94e803e800301ec000801701de01ec00080090b12005c2b28092800301ec00080350aca0e7c0228561095600a405081ca805301ec2b280090b12005c2b08001006a06540888471067223ba000c07b006a15940cb839f008a00242c485810ac6158400b80a500020bac096805d00be00a402084dd0b1e01b41bc8cf080db01ec1bc8cf719ca195403a4029822200a202fc0a5235e04cc014405d80f60de467e403580f615941cf817f008a00242c285890b02158c2b0801700ba113c2a9832d10fa00d40528029022204748d786eb2922017a01ac07b02fe113c2a9832d10fa00d403681bd070642c4237406da4d6527c08886b080bb01ec2b28017001216242c28035073e01142c085630ac202a40528029022204748d786eb11b25244358887f24d61d9c1bc806c8053065c175839f014a04b43338271273e06549e3949f00ba00a4163866d03b608d2054c3390a6202d47ce8f5b022206eca4f80a8816b0ce429888ee80db01ec6288d37072e07cc0cb8271073e34d43338371065e303c1e88375014a0bac1668b91278201b4096833d0c8a163c0be40358a5a1f1408b91d30a521ed4a4f848f006901561dd814c808b01ec00485890ac2005c2b28055008a024e08391d30e89011603d8565002e00242c4804500f615940048589002e158402a809281533b5c05481ad035e3aac1068e66806b474c01a40a99dae041c76491d311d1024e04981bc812f0e7c0c440938ac615941dd405d8cf21a0c0e6404781de041a01ac7c50d3100ce06f848f023e1d7a010c07b0aca2ce2004c07b0ac2005c2b2805d012e02a42c385830012011c0c588ac801302a40e88009273e065c1cf85111ece404c3d58efb2022057c1a880df085e00cc0499367041a4aa44a18195034e3cdc3288ffd020200d40108fd1209e02d4a3b905f049102d60af853f21b20562019c511115a3a849cd8c1102ea00cc270808327be23cc006823b047e08d47e840b180f64f4a054c5f910e9025e2b2805d032e158c2b0809716562c2c593807b16521cac1c0837f10ee2aec56c8869042e465c592409780f6159402e8197073e05fc2b18561011a2cec5888b390bb21caa046c5630ac215943b4808d173e428c196887106fe0e048cb80a9012e2b4c3958118812f0294175812d012d02a62b08565161a1cac5974097842e4a8c55e408d9626113c2a9832d10e20dfc1c0919715be2b0410b8b32810b0de4594405d80f602a404b85630ac2005c2b285111f1603bc77d8f670012042405880850b0602d4809805d11ae237c4698785119e1262042c07b0a2215940548017012e3d9c7c5810901de3bec04685631f72036c4c887950f02030c14d83bb200a0e5404240b59f1604242b285110b0e160c07a90112026037c217815f0932513c82183351ff902c603d8017033e3e2a054c07b012e005c04cc0ef0285025e03d8565002e01cc2b1807b02de02ec0008097076e4012028c07b0ed5001e31e8006805f00bc4f8404d80a2013204bc30d0d220e24054408587264f6203ec3831f720f1c1e292911ff901be052919300de5022025c04b1e923b340e38f9880f7021c972407786ea0dbc00c407589960602030c32f248d01568a080ee80a70bb41018211052609440914051864e0f2c1df404f887a060c7bd81b71dc901361df83c11fa5012e30781bb022501168e98117008348b435840318cce1a4c9c5882f019100be02289f4805319cc33e803a804f1c9404c819101420db41dd81cf058d005602082eb003e00542ff8443004e05e4014807b24fa00542f44029809a038c48f402785d6007c00a85ff095a1dba00ac04f05d6071405287250082005493684f7182e2264076931e802b012c027804102f20bac0e280a50e4a03b40cd8015004e0c3c396934f0a92014c0264015809e01041758725014a007c076804b002a07143df927d052608440cd91bf10ea11fc13d84c114d90056175801f038a00bc1a98fad0e4a02940768111006200540358051051a15d200ac2eb003e))) (q (q (ReplayFast.packedGroup 6 0x1914001800f004a0ce404d8589019600d40da83bb273e0b4c0174041804a0ce404d8037810e3ff2002c0250e4a198c2b580890ace1d542b18645013a003c1378339013600647168eeb018228ec0468a7314ea00140854035801e012c033804e805709b4a47803500560d5c03292a9009900ae3928645000600bc0158043253500be136948f275e1c9432281a9271600d412c809501ba009410e9459006e305c07482f31d1e01a499b94b9067a02cc067802100f204dc01740378e4a19149d7826d291e06a49c58259004a0874a2c827d03ca09b4a4786450e4a05943b1833c806b0ce4012c26d0e4a50247d680250c8a007c01b948f275e4624037884702ca010406e938b00d600d40b9847529710106136836d1f5900de1368fad28120b4c0f2803584da3eb403183ba804b005406a80250067243c9ef8175056d009600a80d525ee4f8c10b85870c8a242a00bc0010ae9003e00880c9001e017c00b80d3013e21e441494350185005e007802500da1584070400f819201740198643013e21fc3b38879105200d40078725002e00941c886f90aae12f4061832f0d96491c86e870f008210cc2f286610d260b341e88037014215d40c79457055a2402050c4e10a22020c00085410672184a019c12501da00d4007805d019200cc012839101860cbc923804100da020c26680d2806700cc064806d0dfa027a01ac03501e9027e5de8024806b017410b803506e20492002c6c90daa001204dc01101610086008809b004209bc423881c81370dd41374067822e4f1a032d157233a0bcc075406380ca05aa02ec0e30049014e072807a807f0ea4063403985d60a4a01bc0f1057900be05c82f91dd23f2414f8fd6804b005c02e40238c5a528a00bc125006e005c01180ec802f030c01b80c9065e0194043856301a601b4266871d024a198c01983752212005c40c814f013e00d2009c1432462039a008c37906ee0094009801113f227fc50187b70aca27da009c379004a0494008837906ee27e44ff8a030dda0e5c80d918320fe00ba008c379004a0dcc00980112812464c10b817f0706014c8c98383281205fc10b8063007e2a6c376803880c7464c1c1940902fe085c3b4806310ce465c5519219154d018e8c98383281205fc85e83e723e204045444053841e00e401f8aa7152a12148cb40398e7a472443b9503152d00961b9801306f200440528363028a1c941bb806501121d540c385670ad6026c2b193ab0236021c092826f1df6050c060806b02c227ca009c379001700e400980c50016014c04680bb004a113c00683830ad6049439d88190f8602d417284ea80a7159c01cc01301e500a63aa8038804b158c033401386c6002e00985690015004e009800d0156292c03183b28027297400581250006294c52c86ed0cca12e405086c922fe460c1bb8a4f10f621e483f89ef105620a401480ff0dc21144a2b8a5507c60fbc1fa80af0c6616cc1198373040a049c00c81350209002e0508a590d9229340098a5d0dda524443c882914a642bc8bf8029149e0ddc4f780ff14aa18cc00540138142296436485630156019c0538a4a8017190c00580a10156155c52e8a590dda004c0f58019028a08ac1148a570bca19845aa814105b20b6c44e80d90d76136401280530255004e52c86ed0142294c3648013149a45fca488a4f10f220a402880ff14aa18cc1b98019028a08ac1148a570bca52a2009d4eb0bca296405086c900a21c3413782d1116a21e44148012815700343aa80510e1a138a044c3ad001b02243aa856b0e4602ac18b800d00a102262b587550ac6159c23380bd011220ec8a092310cd102f63aa808708ce00341c2900481131d542b181b301fa00340cb407d802a407a032c74b001b159c3aa86b7001a487c2b5807d00ca4f6c044406583a20192044c2710cde1c0416a907a80fb00342b586b7243e09c433785670e02492c89693db25420b2a006c00d00fa0ce49259193281d01f604387030eaa15ac35b856701f202f4044800d1ffa07048c9941b00f9022618d8088817b15ac2b380bd0e021c0c043858324664f8c20d80fa801b1d54081800d010e055a081c56b2496021c8218755078d03f60449233100902f605e874b0eaa03f438186b70ace15ac08180f9020e2cfc55c917b16f1041e3aa870323260ce40f08fee8207040c1c9838f1749040e563838d15c903e607c914106b503f6381837506ee02a205ec6b7289100e65588305153e00e453780bd008a04943649123152a44ac43390bd089a000c46588c70ac216242c291090aa629ec34f86a514921b24891912b10da20a43e1886f0fce0cbc1c790dd23ea148c09e831f29ce33341218cc51f5d02f601c8a6f153e2ac402285650505027e19c8e27033900e655880391492538c52e8627008900e61988003060a2ac401c8151226203f400c80a522d20f8c5508045154e18cc55886c9010629241408843065e043a01cc125097a190c54f833100062ac454a8a4929c6297439281030cc2534455380bd0032027c0c38575007220fc25a818f07de4c9404a91bf0355027e392809e82071c940928a951492011455886c9155a1c1c2d0810b0032061c04fc09f031e15d2080c04502022a9c3198ab101060bac421828109622c5a080c0451796085c1b9801881ff155c0a340fd86e60112014ca4b06f2) (ReplayFast.packedGroup 5 0x1c6c01480b70b3e18dc41e8019005a0bac01a8097006f501c0bf8c16806b0014008800b008a020c05a80610125006600880a9140e0062015c02f001e0044002802b0089001e017800f00220014022800700570e9c05a4007805e00d40bf80110176002c0078005008a00a405b84b90ac2021c0548019006e187c316827104de197401f887b007a00240208093000e00ac0424041800a00bc332800b0e4a003c01494590342506c06b84a70a86015201ec82b097219940058725002200a405b859f0c6e1b2c239808528ae082c06840378022001402286ed0e7a00440058725031e021405d85610152133437e4019802202a400280450dda00bc007800b04c2183483e88790f8602d404891d1003100d600880bb0ac200440548005007a0112017c00b005a00440028045017600bc05180b5006a4f9c137403580220014022839105d6029401480b7045e089c04987050ac203340c3808d02fe131c40b402f802202ec01682eb036600140228029016e037c03a80a90dee00bc1c8803504de1974167822f2906089443d887910fe1ef440188290ece1b9c062832f07a2036c0ad85390d36109c1324035802202ec05484cd000a011437b93cf02fe205c2b4808c805b00a403d402b909e07a2014c003001500961a88302803b16142c3801d04d616142c3808710ea4ecc04384bf0b0a21d4482800326c9008e047800301c900560ba93de802717c425685fe801b06cc039818d0f5d00162b5800d000a000c3aa801500a5003600280030eaa02242c393e325ee035c446800d273e4264098400d8eaa001404485632466021c2b38013001d00163aa800d0cc61c8c04380050b0e0ecc44a8050800b065c005800500161d141d9817903be0142002c59d098a12f40ff87ae8007000c01283390136021c0564003804a0ce404d8003103a1c940438001000a00a40118f9c8053003c0da816527ed008e40e80870046003c088949f0699008e007872511ca05940d685ec800b207402b90ab27b9000e012809b067200dc0018005004a026c00c826d0046199c01540238052028c010805923f221e43e1802d0046088c42e802e805b19743e7802c804700a402c8021005a179401791f910f200443e1808b012619842ef86b706a5000e012809b00321c9402080290146315c39e88790f8620a401686cf074a1794001802f05c21414111941d004609bc04583730125008e0e582d30046125c133402f802202d2016c3730189000e0028003004a0ce404d826d0e4a00bc02b91b7066e054c0aa8081005a15d40c7816d09363fcc02d402f800a00bc2ba402b85a600aa017c041000a1994136872505ce)) (q (ReplayFast.packedGroup 4 0x2874018833d08ea0724257400380060022007c009000200340e98005077600cc1698052801b00342c38011001e002405f82eb002646aa008c0150b36004200ad4790012003c00a800927be000ca0d93c100a5005615b881c80230044006c00f00190046004800102f64aac245888f280a00842bd807104a246aa007c00102ea075424580870b12003c000801b0f55002e002808704d6003c00a80010022044400580f6802b0edc0088001004a0e7c088834f000600541b6939f032a009c0e6802303b618fc03f4015800201f40bc801d0091004600480010006003492593650d6100360048003056e014a005d22b00010026000826b032d0006000800b001215ec3a2400b8b120022000c08704d6474c0068001000a003c023800b01de161c2c485ff0472005c30e90490679003613591d3001e0054023400984d6021c0078009000248cc04c400b81de070a004ce5f0019001e00880c50022001c0468005008a1bb4017800f005202dc01594b310f61ef4004920d04dd00260038011001600a405b800900ed002e01780050ae9002600880bb000e023401580190012199c005872504e20bac01680970c7e00ec898910d03c500b60088005008a1bb4a59800b04e221dc85280368033001400880450dda113ca59887b001609c443b90a50cb6) (ReplayFast.packedGroup 1 0x7001600243928001001a074c1a78351280a00141dd800f0006014c05282b7003e00e408881750272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27530 : (runProg 6 (evenMask 217) (s27530,get4 s27530 0) p27530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h91 h96 h109 h111 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7781 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4766 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z5374 u109 109),Z1763,Z1763⟩,⟨(R u53 Z2722 53),Z6426,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3950,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1093 30),(R Z4862 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨(R u120 Z2899 120),Z6781,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z387,Z4198,Z387,Z387⟩,⟨Z1322,Z4991,Z1322,Z1322⟩,⟨Z2180,Z5755,Z2180,Z2180⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z602,Z4566,Z602,Z602⟩,⟨(R u30 Z1520 30),Z5148,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6098 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3386,(R Z7369 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,(R Z4785 u78 78),Z916,Z916⟩,⟨(R u4 Z1822 4),(R Z5421 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6506,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4002 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,(R Z4889 u78 78),Z1137,Z1137⟩,⟨(R u111 Z2018 111),(R Z5564 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2922 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4291,Z436,Z436⟩,⟨Z1364,Z5027,Z1364,Z1364⟩,⟨(R u111 Z2222 111),(R Z5795 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7122,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z654,(R Z4642 u109 109),Z654,Z654⟩,⟨Z1569,(R Z5208 u91 91),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,(R Z7457 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3805,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5471 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6630,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z301,(R Z4042 u78 78),Z301,Z301⟩,⟨Z1172,Z4920,Z1172,Z1172⟩,⟨(R u120 Z2072 120),(R Z5664 u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2943 121),Z6921,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,(R Z4366 u91 91),Z512,Z512⟩,⟨(R (R Z1446 u96 96) u124 124),Z5071,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2266,Z5868,Z2266,Z2266⟩,⟨(R Z3237 u47 47),Z7181,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z716,(R Z4722 u124 124),Z716,Z716⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5276,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2608,Z6266,Z2608,Z2608⟩,⟨Z3574,Z7514,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3864,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z4839 u78 78),Z1023,Z1023⟩,⟨Z1937,(R (R Z5507 u91 91) u124 124),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6710 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4122,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z4952 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨(R u121 Z2979 121),(R Z6978 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4474,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5106,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z6014 u46 46),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3331,(R Z7264 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z745,(R Z4746 u78 78),Z745,Z745⟩,⟨Z1706,(R (R Z5319 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2662,(R Z6334 u46 46),Z2662,Z2662⟩,⟨Z3647,(R Z7666 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7822 u64 64),(R u1 Z9 1)⟩,⟨Z885,(R Z4770 u78 78),Z885,Z885⟩,⟨Z1787,(R Z5387 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2727 53),(R Z6446 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3976 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R Z4867 u78 78),Z1114,Z1114⟩,⟨Z1975,Z5546,Z1975,Z1975⟩,⟨(R u120 Z2903 120),(R Z6789 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4242 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1334,Z5000,Z1334,Z1334⟩,⟨Z2185,(R (R Z5765 u109 109) u124 124),Z2185,Z2185⟩,⟨Z3060,Z7057,Z3060,Z3060⟩⟩,⟨⟨Z615,Z4582,Z615,Z615⟩,⟨(R u32 Z1556 32),(R Z5157 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6110,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3415,(R Z7391 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z4790 u78 78),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z5429 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z6518 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z249,(R Z4012 u78 78),Z249,Z249⟩,⟨Z1153,(R (R Z4895 u78 78) u124 124),Z1153,Z1153⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z6890,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z462,(R Z4303 u124 124),Z462,Z462⟩,⟨(R u32 Z1395 32),(R Z5034 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,(R Z5814 u124 124),Z2230,Z2230⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7144 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4682 u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1573,(R (R Z5219 u91 91) u124 124),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R Z7470 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4812 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R Z5478 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R Z6650 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z321,(R Z4046 u78 78),Z321,Z321⟩,⟨Z1179,Z4935,Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z5670,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z6928 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4384,Z518,Z518⟩,⟨(R u30 Z1455 30),Z5078,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u112 Z2279 112),Z5962,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u111 Z3247 111),Z7191,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z728 u47 47),Z4732,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5286 u109 109),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2613,(R Z6280 u46 46),Z2613,Z2613⟩,⟨Z3591,(R Z7584 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R Z4844 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z5523,Z1951,Z1951⟩,⟨(R u117 Z2843 117),(R Z6730 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4142,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1251 57),(R (R Z4963 u91 91) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2159 u46 46),Z5719,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2998 u124 124),(R Z6988 u46 46),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4490,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1508 30),Z5113,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z6034,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩,⟨⟨(R u111 Z749 111),(R Z4751 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1729,Z5331,Z1729,Z1729⟩,⟨Z2670,Z6350,Z2670,Z2670⟩,⟨Z3677,(R (R Z7684 u46 46) u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R (R Z7839 u46 46) u64 64),(R u1 Z16 1)⟩,⟨Z895,(R Z4775 u78 78),Z895,Z895⟩,⟨Z1799,(R Z5396 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6474,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3983 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1124 u94 94),(R (R Z4873 u78 78) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2001 u47 47),Z5553,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2907 120),Z6818,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z5010,Z1338,Z1338⟩,⟨Z2189,Z5778,Z2189,Z2189⟩,⟨(R Z3075 u64 64),Z7071,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z639,Z4599,Z639,Z639⟩,⟨(R u32 Z1560 32),(R Z5170 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2495 112),Z6142,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3424,Z7423,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R (R Z4796 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5452 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6578,Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4019 u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1157,(R (R Z4902 u78 78) u124 124),Z1157,Z1157⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5584 u124 124),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2934 121),Z6902,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z470,Z4310,Z470,Z470⟩,⟨Z1404,Z5045,Z1404,Z1404⟩,⟨Z2235,(R Z5830 u109 109),Z2235,Z2235⟩,⟨(R Z3207 u94 94),(R Z7159 u46 46),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z669 30),Z4692,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1599,Z5234,Z1599,Z1599⟩,⟨Z2582,Z6226,Z2582,Z2582⟩,⟨Z3495,(R Z7478 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4817 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),(R Z6670 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z330,Z4068,Z330,Z330⟩,⟨Z1211,Z4940,Z1211,Z1211⟩,⟨(R u57 Z2100 57),Z5678,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),Z6938,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4398,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,(R Z5085 u124 124),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u47 47),Z5978,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u120 Z3292 120),Z7197,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z733,(R (R Z4736 u78 78) u91 91),Z733,Z733⟩,⟨(R (R u32 Z1631 32) u64 64),Z5306,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2639,Z6302,Z2639,Z2639⟩,⟨Z3619,(R (R Z7629 u46 46) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z4849 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,Z5530,Z1959,Z1959⟩,⟨(R u117 Z2848 117),(R Z6747 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4158 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z4969,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,(R Z5730 u109 109),Z2167,Z2167⟩,⟨(R u57 Z3002 57),(R Z7015 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4510,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5129,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u111 Z2446 111),Z6050,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3355,Z7301,Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4756 u78 78),Z758,Z758⟩,⟨Z1744,Z5338,Z1744,Z1744⟩,⟨Z2690,Z6382,Z2690,Z2690⟩,⟨Z3691,Z7707,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R (R Z4781 u78 78) u124 124),Z911,Z911⟩,⟨Z1815,(R Z5415 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z6490 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3990 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1128 u94 94),(R (R Z4878 u78 78) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 Z2008 111),Z5558,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 Z2911 120),(R Z6862 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5019,Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z5787 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7103 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4613,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1565,(R Z5190 u124 124),Z1565,Z1565⟩,⟨(R u112 Z2499 112),Z6162,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4801 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5461 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z6598 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4032 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1163,Z4912,Z1163,Z1163⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5654,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2939 121),Z6910,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4334 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5054 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨(R (R Z3232 u47 47) u64 64),Z7173,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z708,Z4706,Z708,Z708⟩,⟨(R Z1603 u96 96),Z5268,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,Z6238,Z2602,Z2602⟩,⟨Z3536,(R (R Z7485 u46 46) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5498 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R Z6686 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4110 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1221 120),(R Z4944 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2119 121),(R Z5686 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),(R Z6945 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),(R (R Z5094 u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2386 112),Z5994,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨Z739,(R Z4741 u78 78),Z739,Z739⟩,⟨(R u65 Z1694 65),(R Z5313 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6318,Z2658,Z2658⟩,⟨Z3641,(R Z7642 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1082,(R Z4857 u78 78),Z1082,Z1082⟩,⟨Z1966,(R Z5534 u109 109),Z1966,Z1966⟩,⟨(R u120 Z2894 120),Z6768,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4182,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1300 30),Z4974,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨(R u57 Z3012 57),(R Z7030 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4550,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5139,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6078,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3375,(R Z7342 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4760 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5360 u124 124),Z1755,Z1755⟩,⟨(R u120 Z2699 120),Z6402,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3710,(R Z7723 u46 46),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7786 u64 64),(R u1 Z5 1)⟩,⟨Z859,(R Z4767 u78 78),Z859,Z859⟩,⟨Z1764,(R Z5379 u124 124),Z1764,Z1764⟩,⟨(R u53 Z2724 53),Z6430,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3954,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z4863 u78 78),Z1103,Z1103⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨(R u120 Z2900 120),Z6782,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z4992,Z1328,Z1328⟩,⟨Z2182,(R Z5758 u124 124),Z2182,Z2182⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z603,Z4567,Z603,Z603⟩,⟨Z1553,(R Z5149 u109 109),Z1553,Z1553⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6100 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3390,(R Z7379 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4787 u78 78),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z5422 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R Z4004 u78 78),Z225,Z225⟩,⟨Z1146,(R (R Z4891 u78 78) u124 124),Z1146,Z1146⟩,⟨(R u111 Z2021 111),(R Z5565 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2926 57),Z6884,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4296,Z440,Z440⟩,⟨Z1366,Z5028,Z1366,Z1366⟩,⟨Z2224,Z5802,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7123,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4646 u109 109),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1570,(R Z5212 u91 91),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6182,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7460 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R u4 Z980 4),(R (R Z4807 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R Z5472 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6634,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z302,(R Z4043 u78 78),Z302,Z302⟩,⟨Z1175,(R Z4922 u91 91),Z1175,Z1175⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5666,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 Z2944 121),Z6923,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z514,(R Z4368 u91 91),Z514,Z514⟩,⟨Z1447,(R Z5073 u91 91),Z1447,Z1447⟩,⟨(R Z2267 u48 48),(R Z5872 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u111 Z3243 111),Z7183,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z717,(R Z4723 u124 124),Z717,Z717⟩,⟨(R u32 Z1611 32),(R Z5277 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,Z6270,Z2609,Z2609⟩,⟨Z3575,(R Z7574 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R Z4840 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,(R Z5508 u91 91),Z1940,Z1940⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6716,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z4956 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z5714 u124 124),Z2145,Z2145⟩,⟨(R u121 Z2980 121),(R Z6981 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4478,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5107 u109 109),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6022,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3333,(R Z7274 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4748 u78 78) u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1712,(R (R Z5324 u91 91) u124 124),Z1712,Z1712⟩,⟨Z2665,(R Z6336 u46 46),Z2665,Z2665⟩,⟨Z3651,(R Z7672 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨Z887,(R Z4772 u78 78),Z887,Z887⟩,⟨Z1788,Z5388,Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z6450,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3980 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,(R (R Z4868 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1976,Z5549,Z1976,Z1976⟩,⟨(R u120 Z2904 120),(R Z6792 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4246,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1335 u94 94),(R Z5004 u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2186,(R Z5766 u109 109),Z2186,Z2186⟩,⟨Z3072,Z7063,Z3072,Z3072⟩⟩,⟨⟨Z619,Z4586,Z619,Z619⟩,⟨(R u32 Z1557 32),(R Z5162 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2491 112),Z6114,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3417,(R (R Z7394 u46 46) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4791 u78 78) u109 109),Z940,Z940⟩,⟨(R u4 Z1833 4),(R Z5430 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z6526,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z250,(R Z4013 u78 78),Z250,Z250⟩,⟨Z1154,(R Z4896 u78 78),Z1154,Z1154⟩,⟨Z2034,(R Z5578 u124 124),Z2034,Z2034⟩,⟨(R u121 Z2931 121),(R Z6897 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z464,(R Z4304 u124 124),Z464,Z464⟩,⟨Z1398,(R Z5035 u109 109),Z1398,Z1398⟩,⟨(R u111 Z2232 111),Z5816,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3201,Z7147,Z3201,Z3201⟩⟩,⟨⟨Z663,(R Z4683 u124 124),Z663,Z663⟩,⟨Z1593,(R Z5220 u91 91),Z1593,Z1593⟩,⟨Z2560,Z6210,Z2560,Z2560⟩,⟨Z3488,(R Z7473 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4814 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z5479 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z6654,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z327,(R Z4047 u78 78),Z327,Z327⟩,⟨Z1181,Z4936,Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z5671,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z6931 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z526,Z4386,Z526,Z526⟩,⟨Z1473,Z5079,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z5966,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u111 Z3256 111),Z7193,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4733 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z5289 u109 109) u124 124),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2623,Z6286,Z2623,Z2623⟩,⟨Z3593,Z7586,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z5524 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2844 117),Z6737,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4146,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z4964 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z5722 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,(R Z6991 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4502 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1509 30),Z5114,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6038,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩,⟨⟨(R u111 Z750 111),(R Z4752 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1734,(R Z5332 u109 109),Z1734,Z1734⟩,⟨Z2675,Z6358,Z2675,Z2675⟩,⟨Z3684,(R Z7687 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7845 u46 46) u64 64),(R u1 Z18 1)⟩,⟨Z897,(R (R Z4776 u78 78) u109 109),Z897,Z897⟩,⟨Z1808,(R Z5405 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z6478 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3984 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R Z4874 u78 78),Z1125,Z1125⟩,⟨(R Z2003 u47 47),Z5554,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2908 120),(R Z6828 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4258,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),Z5011,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨Z3076,Z7077,Z3076,Z3076⟩⟩,⟨⟨(R Z646 u78 78),Z4602,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1561 32),(R Z5171 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2496 112),Z6146,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3425,Z7425,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R Z4797 u78 78),Z966,Z966⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z6586 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4020 u78 78) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,(R Z4903 u78 78),Z1158,Z1158⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5585 u124 124),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2936 121),Z6906,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z476,(R Z4314 u91 91),Z476,Z476⟩,⟨(R u32 Z1407 32),Z5046,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,(R Z5831 u109 109),Z2239,Z2239⟩,⟨(R Z3208 u94 94),(R Z7162 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z705,(R Z4699 u124 124),Z705,Z705⟩,⟨(R (R Z1600 u91 91) u96 96),Z5258,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2585,(R Z6229 u64 64),Z2585,Z2585⟩,⟨Z3498,(R Z7479 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R (R Z5487 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z6674 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z332,Z4077,Z332,Z332⟩,⟨(R u120 Z1212 120),Z4941,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),Z5679,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2952 57),Z6939,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4410 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1495 u94 94),Z5086,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5982,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u112 Z3293 112),(R Z7198 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z734,(R Z4737 u78 78),Z734,Z734⟩,⟨(R u1 Z1663 1),(R Z5310 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6305,Z2647,Z2647⟩,⟨Z3620,Z7634,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z4850 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z5531,Z1961,Z1961⟩,⟨(R u120 Z2890 120),Z6749,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z4970,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5731 u109 109),Z2171,Z2171⟩,⟨(R u57 Z3003 57),(R Z7021 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4518,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5136,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u111 Z2447 111),Z6054,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3357,Z7302,Z3357,Z3357⟩⟩,⟨⟨(R u32 Z761 32),(R Z4757 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1746,Z5339,Z1746,Z1746⟩,⟨(R Z2691 u56 56),(R Z6386 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3692,(R Z7708 u46 46),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,(R Z4782 u78 78),Z913,Z913⟩,⟨Z1816,(R Z5416 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2739 117),(R Z6491 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3992 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1129,Z1129⟩,⟨Z2010,(R Z5560 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2914 57),(R Z6865 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z5020,Z1353,Z1353⟩,⟨(R u111 Z2216 111),Z5788,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4614,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1566,Z5192,Z1566,Z1566⟩,⟨(R u112 Z2500 112),(R Z6166 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3441,Z7438,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3797,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R (R Z4802 u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1854 68),(R Z5462 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z6614 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,(R (R Z4039 u78 78) u124 124),Z281,Z281⟩,⟨Z1164,(R Z4913 u109 109),Z1164,Z1164⟩,⟨(R u120 Z2068 120),Z5661,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2940 121),(R Z6913 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4346 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5056,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2256,(R Z5860 u124 124),Z2256,Z2256⟩,⟨(R Z3233 u64 64),Z7177,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z710,Z4707,Z710,Z710⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5269 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2605,Z6242,Z2605,Z2605⟩,⟨Z3538,Z7490,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z4824 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u109 109),(R (R Z5500 u91 91) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2820 53),(R Z6694 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4113,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1224 120),(R Z4949 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),Z5700,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),(R Z6958 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,(R Z5100 u91 91),Z1499,Z1499⟩,⟨(R u112 Z2388 112),Z6002,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,(R Z7244 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u111 Z740 111),(R Z4742 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u65 Z1698 65),(R Z5316 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6322,Z2659,Z2659⟩,⟨Z3642,(R Z7656 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u30 Z1087 30),(R Z4858 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1968,Z5536,Z1968,Z1968⟩,⟨(R u120 Z2895 120),Z6774,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4184,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z4976 u124 124),Z1302,Z1302⟩,⟨Z2177,(R Z5750 u124 124),Z2177,Z2177⟩,⟨(R u57 Z3013 57),(R (R Z7033 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4554,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1517 30),(R Z5140 u109 109),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 (R u111 Z2483 111) 112),Z6082,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3376,Z7344,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4762 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z5362,Z1760,Z1760⟩,⟨(R u120 Z2704 120),Z6406,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3712,(R Z7726 u64 64),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R (R Z7793 u46 46) u64 64),(R u1 Z7 1)⟩,⟨Z864,(R Z4768 u78 78),Z864,Z864⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z6434 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3963 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R (R Z4865 u78 78) u124 124),Z1105,Z1105⟩,⟨Z1973,Z5542,Z1973,Z1973⟩,⟨(R u120 Z2901 120),Z6787,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4214,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z4993,Z1329,Z1329⟩,⟨Z2183,Z5759,Z2183,Z2183⟩,⟨(R u121 Z3039 121),Z7048,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z609,(R Z4578 u124 124),Z609,Z609⟩,⟨(R u32 Z1554 32),(R Z5154 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u111 Z2488 111) 112),Z6102,(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3412,(R Z7384 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z4788 u78 78),Z922,Z922⟩,⟨(R u4 Z1827 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z6514,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4008 u78 78),Z228,Z228⟩,⟨Z1150,(R Z4892 u78 78),Z1150,Z1150⟩,⟨(R u111 Z2023 111),Z5572,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2928 57),Z6885,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,(R Z4301 u124 124),Z459,Z459⟩,⟨Z1367,(R Z5030 u109 109),Z1367,Z1367⟩,⟨(R u111 Z2226 111),Z5805,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨Z1571,(R Z5213 u91 91),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z7468,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z303,(R Z4044 u78 78),Z303,Z303⟩,⟨Z1177,Z4923,Z1177,Z1177⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5667,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2945 121),Z6924,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z515,Z4380,Z515,Z515⟩,⟨(R u30 Z1450 30),Z5074,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2268 u48 48),Z5954,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3244,(R Z7184 u46 46),Z3244,Z3244⟩⟩,⟨⟨Z719,(R Z4726 u124 124),Z719,Z719⟩,⟨(R u32 Z1612 32),(R Z5282 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2610,Z6274,Z2610,Z2610⟩,⟨Z3577,(R Z7577 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R (R Z4841 u78 78) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1945 u46 46),Z5521,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6725,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4130 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z4957 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z6983,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4482 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1505 30),Z5110,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z6026 u64 64),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3337,(R Z7279 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u111 Z747 111),(R Z4749 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1720,(R Z5325 u91 91),Z1720,Z1720⟩,⟨Z2666,Z6342,Z2666,Z2666⟩,⟨Z3671,(R Z7677 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R (R Z7829 u46 46) u64 64),(R u1 Z13 1)⟩,⟨Z889,(R Z4773 u78 78),Z889,Z889⟩,⟨Z1789,(R (R Z5394 u109 109) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6458,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3981 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R Z4870 u78 78),Z1121,Z1121⟩,⟨Z1977,Z5550,Z1977,Z1977⟩,⟨(R u120 Z2905 120),Z6795,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4250,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1336 u94 94),Z5006,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,(R Z5767 u109 109),Z2187,Z2187⟩,⟨(R Z3073 u64 64),(R Z7064 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z620,(R Z4590 u109 109),Z620,Z620⟩,⟨(R u32 Z1558 32),Z5163,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2492 112),Z6118,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3420,Z7400,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,(R Z4793 u78 78),Z944,Z944⟩,⟨(R u4 Z1834 4),(R Z5444 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6529 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z254,(R Z4014 u78 78),Z254,Z254⟩,⟨Z1155,(R Z4897 u78 78),Z1155,Z1155⟩,⟨(R Z2052 u48 48),Z5579,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),(R Z6900 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z466,Z4306,Z466,Z466⟩,⟨(R u32 Z1400 32),Z5042,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2233 111),(R Z5823 u109 109),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3205,(R Z7154 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u30 Z664 30),Z4686,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1594,(R Z5221 u91 91),Z1594,Z1594⟩,⟨Z2576,Z6214,Z2576,Z2576⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4815 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R Z5482 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z6658 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z328,(R Z4048 u78 78),Z328,Z328⟩,⟨Z1182,(R Z4937 u91 91),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5672 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2949 57),Z6935,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4388,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1484,(R Z5080 u109 109),Z1484,Z1484⟩,⟨(R Z2292 u124 124),Z5970,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u111 Z3257 111),Z7194,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4734 u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5290 u109 109),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2634,Z6294,Z2634,Z2634⟩,⟨Z3596,(R Z7601 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R Z4847 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1955,Z5527,Z1955,Z1955⟩,⟨(R u117 Z2845 117),Z6743,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4150,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z4965 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨(R u57 Z3000 57),(R Z7005 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4503 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1510 30),Z5127,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u111 Z2444 111),Z6042,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3352,Z7299,Z3352,Z3352⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4753 u78 78) u91 91),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1738,Z5335,Z1738,Z1738⟩,⟨Z2680,Z6374,Z2680,Z2680⟩,⟨Z3686,Z7698,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,(R Z4778 u78 78),Z901,Z901⟩,⟨Z1813,Z5407,Z1813,Z1813⟩,⟨(R u53 Z2736 53),Z6486,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3986 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1126 u94 94),(R Z4875 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 Z2005 111),(R Z5556 u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2909 120),Z6831,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4266,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R Z5013 u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2210 u47 47),Z5782,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3077 u64 64),(R Z7078 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4609 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),Z5181,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2497 112),Z6150,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3427,Z7428,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),(R Z4798 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z6588 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z277,(R Z4026 u78 78),Z277,Z277⟩,⟨Z1160,Z4905,Z1160,Z1160⟩,⟨(R u112 Z2058 112),Z5586,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2937 121),Z6908,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,(R Z4322 u91 91),Z482,Z482⟩,⟨(R u32 Z1412 32),Z5049,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2242,(R (R Z5835 u109 109) u124 124),Z2242,Z2242⟩,⟨(R Z3209 u94 94),(R Z7166 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z706,Z4702,Z706,Z706⟩,⟨(R (R Z1601 u91 91) u96 96),Z5259,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2598,(R Z6230 u64 64),Z2598,Z2598⟩,⟨Z3500,(R Z7482 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z4820 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5494 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z6682,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,⟨(R u120 Z1215 120),Z4942,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2112 121),(R Z5682 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4412 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1496 u94 94),Z5087,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2320 u46 46),Z5985,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7201 u64 64),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4739 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u65 Z1689 65),(R Z5311 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6306,Z2648,Z2648⟩,⟨Z3635,Z7637,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z5532,Z1963,Z1963⟩,⟨(R u120 Z2892 120),Z6759,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4170,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z4971 u109 109),Z1288,Z1288⟩,⟨Z2173,Z5741,Z2173,Z2173⟩,⟨(R u57 Z3010 57),(R Z7026 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4520,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5137,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6066,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3359,(R Z7303 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R Z780 u48 48),(R Z4758 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1749,Z5353,Z1749,Z1749⟩,⟨(R u120 Z2693 120),Z6394,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3696,(R Z7711 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,(R Z4783 u78 78),Z914,Z914⟩,⟨Z1817,Z5417,Z1817,Z1817⟩,⟨(R u117 Z2740 117),(R Z6492 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3994 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R Z4881 u78 78) u109 109),Z1134,Z1134⟩,⟨(R u111 Z2012 111),(R Z5561 u109 109),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2917 57),(R Z6870 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨(R u111 Z2220 111),(R (R Z5793 u109 109) u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4615,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1567,(R Z5200 u109 109),Z1567,Z1567⟩,⟨(R u112 Z2506 112),Z6170,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3462,(R Z7440 u46 46),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4803 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z6622,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z290,(R (R Z4040 u78 78) u124 124),Z290,Z290⟩,⟨Z1165,Z4916,Z1165,Z1165⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5662,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2941 121),(R Z6916 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4358 u91 91) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5063,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2258,Z5862,Z2258,Z2258⟩,⟨(R (R Z3234 u47 47) u64 64),Z7179,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z711,Z4708,Z711,Z711⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5274 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2606,Z6246,Z2606,Z2606⟩,⟨Z3540,Z7501,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3862,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R Z4825 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5502 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4115,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),Z4950,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),Z5701,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R Z6967 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5101 u91 91),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2391,Z6006,Z2391,Z2391⟩,⟨Z3320,(R Z7247 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4743 u78 78) u109 109),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u65 Z1700 65),(R Z5317 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6326,Z2660,Z2660⟩,⟨Z3644,(R Z7659 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z4859 u78 78),Z1088,Z1088⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u120 Z2896 120),(R Z6775 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4186,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1305 30),Z4977,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2178,Z5752,Z2178,Z2178⟩,⟨(R u57 Z3014 57),(R Z7036 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4558 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1518 30),(R Z5145 u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6086 u46 46),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3382,(R Z7349 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4763 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5370 u124 124),Z1761,Z1761⟩,⟨(R Z2716 u124 124),Z6414,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3713,(R (R Z7729 u46 46) u64 64),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R (R Z7814 u46 46) u64 64),(R u1 Z8 1)⟩,⟨Z882,(R (R Z4769 u78 78) u91 91),Z882,Z882⟩,⟨Z1782,(R Z5382 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z6442,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,(R Z3974 u78 78),Z175,Z175⟩,⟨Z1108,(R Z4866 u78 78),Z1108,Z1108⟩,⟨Z1974,(R Z5543 u109 109),Z1974,Z1974⟩,⟨(R u120 Z2902 120),Z6788,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4222 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1330,(R Z4999 u124 124),Z1330,Z1330⟩,⟨Z2184,Z5760,Z2184,Z2184⟩,⟨(R (R Z3050 u91 91) u124 124),Z7053,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z614,(R Z4579 u124 124),Z614,Z614⟩,⟨(R u32 Z1555 32),Z5156,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6106,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3413,(R Z7388 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z4789 u78 78),Z935,Z935⟩,⟨(R u4 Z1828 4),(R (R Z5428 u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z6517 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z248,(R Z4010 u78 78),Z248,Z248⟩,⟨Z1151,(R Z4893 u78 78),Z1151,Z1151⟩,⟨Z2026,Z5575,Z2026,Z2026⟩,⟨(R u57 Z2929 57),Z6886,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,(R Z4302 u124 124),Z461,Z461⟩,⟨Z1394,(R (R Z5033 u109 109) u124 124),Z1394,Z1394⟩,⟨(R u111 Z2228 111),Z5809,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3158,(R Z7127 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u30 Z658 30),Z4676,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1572,(R Z5216 u91 91),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6198,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z7469,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4811 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z5475 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),Z6646,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z306,(R Z4045 u78 78),Z306,Z306⟩,⟨Z1178,Z4928,Z1178,Z1178⟩,⟨Z2083,(R Z5669 u124 124),Z2083,Z2083⟩,⟨Z2946,Z6925,Z2946,Z2946⟩⟩,⟨⟨Z517,Z4382,Z517,Z517⟩,⟨(R u30 Z1453 30),Z5077,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u112 Z2269 112),Z5958,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3246,(R Z7187 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R u32 Z1614 32),Z5283,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2611,(R Z6278 u46 46),Z2611,Z2611⟩,⟨Z3579,Z7580,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R Z4843 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),Z5522,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6727 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4134,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z4958 u91 91) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2157 u46 46),Z5716,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),Z6986,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4489,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1506 30),(R Z5112 u124 124),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6030,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3339,(R (R Z7289 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z748,(R Z4750 u78 78),Z748,Z748⟩,⟨Z1726,(R Z5326 u91 91),Z1726,Z1726⟩,⟨Z2668,(R Z6346 u64 64),Z2668,Z2668⟩,⟨Z3675,(R Z7681 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R Z7836 u64 64),(R u1 Z14 1)⟩,⟨Z890,(R Z4774 u78 78),Z890,Z890⟩,⟨Z1790,(R Z5395 u109 109),Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6470,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z3982 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1123 u94 94),(R Z4871 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1984,(R Z5551 u109 109),Z1984,Z1984⟩,⟨(R u120 Z2906 120),(R Z6805 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4252,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R Z5009 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨(R Z3074 u64 64),(R Z7067 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z637,Z4598,Z637,Z637⟩,⟨(R u32 Z1559 32),(R (R Z5169 u109 109) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 Z2494 112),Z6126,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3422,(R Z7407 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,(R Z4794 u78 78),Z947,Z947⟩,⟨(R u4 Z1836 4),(R (R Z5446 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z6530 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z264,(R Z4016 u78 78),Z264,Z264⟩,⟨Z1156,(R (R Z4901 u78 78) u124 124),Z1156,Z1156⟩,⟨(R Z2053 u56 56),Z5580,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2933 121),Z6901,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z469,Z4308,Z469,Z469⟩,⟨(R u32 Z1401 32),(R Z5044 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2234 111),(R Z5826 u109 109),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3206 u94 94),(R Z7157 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u30 Z666 30),Z4690,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1595,Z5225,Z1595,Z1595⟩,⟨Z2581,(R Z6218 u46 46),Z2581,Z2581⟩,⟨Z3493,(R Z7475 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4816 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z6666,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z329,Z4066,Z329,Z329⟩,⟨(R u32 Z1184 32),Z4938,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2099 57),Z5675,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2950 57),Z6937,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z541,(R Z4392 u109 109),Z541,Z541⟩,⟨Z1485,Z5082,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u47 47),Z5974,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3259,Z7195,Z3259,Z3259⟩⟩,⟨⟨Z732,(R Z4735 u78 78),Z732,Z732⟩,⟨(R u32 Z1623 32),Z5301,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,Z6298,Z2635,Z2635⟩,⟨Z3613,(R Z7604 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z4848 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z5529 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2847 117),(R Z6744 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4154,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z4967,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,(R (R Z5729 u109 109) u124 124),Z2166,Z2166⟩,⟨(R u57 Z3001 57),(R Z7008 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4506,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5128,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u111 Z2445 111),Z6046,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3353,Z7300,Z3353,Z3353⟩⟩,⟨⟨Z752,(R Z4754 u78 78),Z752,Z752⟩,⟨Z1743,(R Z5337 u124 124),Z1743,Z1743⟩,⟨Z2681,Z6378,Z2681,Z2681⟩,⟨Z3690,(R Z7704 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R Z4779 u78 78),Z908,Z908⟩,⟨Z1814,(R Z5409 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2737 117),(R Z6489 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3988 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1127 u94 94),(R (R Z4877 u78 78) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2007,Z5557,Z2007,Z2007⟩,⟨(R u120 Z2910 120),(R Z6835 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4272,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R Z5018 u124 124),Z1344,Z1344⟩,⟨(R Z2212 u47 47),(R Z5786 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3078 u64 64),(R Z7081 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4610 u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1563 32),Z5186,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 Z2498 112),(R Z6154 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3428,(R Z7433 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3791,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4799 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5458 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),Z6594,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4028 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1161,Z4911,Z1161,Z1161⟩,⟨(R u120 Z2059 120),Z5653,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2938 121),Z6909,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4330 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5050,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2245,(R Z5837 u109 109),Z2245,Z2245⟩,⟨Z3211,(R (R Z7169 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z707,Z4705,Z707,Z707⟩,⟨(R (R Z1602 u91 91) u96 96),Z5266,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2601,Z6234,Z2601,Z2601⟩,⟨Z3503,(R Z7484 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4821 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5497 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z6685 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R Z4089 u109 109),Z334,Z334⟩,⟨(R u120 Z1218 120),Z4943,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2117 121),(R Z5685 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),(R Z6942 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨(R Z1497 u94 94),(R Z5092 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2385 112),Z5986,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7237 u64 64),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z737,(R Z4740 u78 78),Z737,Z737⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6314,Z2649,Z2649⟩,⟨Z3639,(R Z7639 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,(R (R Z4856 u78 78) u124 124),Z1076,Z1076⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨(R u120 Z2893 120),Z6764,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4178 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1299 30),Z4973,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨(R u57 Z3011 57),(R Z7027 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4542 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5138,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6074,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3373,(R Z7306 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4759 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1750,(R Z5355 u109 109),Z1750,Z1750⟩,⟨(R u120 Z2698 120),(R Z6398 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3707,(R Z7719 u46 46),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R (R Z4784 u78 78) u91 91),Z915,Z915⟩,⟨Z1818,(R Z5420 u91 91),Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z6498,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3996 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R (R Z4882 u78 78) u109 109),Z1135,Z1135⟩,⟨(R u111 Z2014 111),(R (R Z5563 u109 109) u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2921 57),(R Z6877 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5026 u124 124),Z1363,Z1363⟩,⟨(R u111 Z2221 111),(R Z5794 u109 109),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7120,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z653,(R (R Z4638 u109 109) u124 124),Z653,Z653⟩,⟨Z1568,(R Z5205 u124 124),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,(R Z7443 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4804 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R (R Z5470 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6626 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z291,(R Z4041 u78 78),Z291,Z291⟩,⟨Z1169,Z4919,Z1169,Z1169⟩,⟨(R u112 Z2071 112),Z5663,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2942 121),Z6917,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R Z4362 u91 91),Z493,Z493⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5064,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),(R Z5867 u124 124),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7180,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z713,(R Z4721 u124 124),Z713,Z713⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5275,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2607,Z6250,Z2607,Z2607⟩,⟨Z3572,(R Z7511 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3863,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4838 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R (R Z5506 u91 91) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2822 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4117,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z4951,Z1235,Z1235⟩,⟨(R Z2131 u109 109),(R Z5705 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2978 121),(R Z6970 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4470,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5105,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6010,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3327,(R Z7261 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u111 Z744 111),(R Z4745 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1703 65),(R Z5318 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6330,Z2661,Z2661⟩,⟨Z3645,(R Z7663 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1090 30),(R (R Z4860 u78 78) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1970,(R Z5539 u124 124),Z1970,Z1970⟩,⟨(R u120 Z2898 120),(R Z6778 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,Z4978,Z1317,Z1317⟩,⟨Z2179,(R Z5753 u109 109),Z2179,Z2179⟩,⟨(R u57 Z3015 57),Z7037,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,Z4565,Z599,Z599⟩,⟨(R u30 Z1519 30),Z5146,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6094,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3385,(R Z7366 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4765 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z5371,Z1762,Z1762⟩,⟨(R u53 Z2721 53),Z6422,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3716,(R Z7732 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27530 ok27530)
