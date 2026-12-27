import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s32937 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 786510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342723) (lf 846761398985261082) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175177957) (lf 1153024871048380472) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646737) (lf 1089632) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 837765192095285294) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 124806918438968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852433461)) (node (node (lf 14161191059) (lf 8926265398) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1080966172667281466) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 720652911562194956) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3244301)) (node (node (lf 10805764239) (lf 11543429164) (lf 10805764239) (lf 10805764239)) (node (lf 8389107771) (lf 1022413881831981068) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798918) (lf 7010555469509138186272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 16107044950) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 1022424878290599968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 990895278289190972) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1032199) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1135002772065714222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 972880880249536572) (lf 53331750412365) (lf 53331750412365)) (lf 17248886969)) (node (node (lf 810731505810817156) (lf 954875280114745420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1135019264605683788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 7969714093854136991758) (lf 1728667) (lf 1728667)) (lf 3227927)) (node (node (lf 855771900466610318) (lf 126455514972206) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1135011022429913260) (lf 1022408384407977998) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454243913) (lf 8117423164328507850784) (lf 62129454243913) (lf 62129454243913)) (lf 3162439))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 16107159664) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1022435873675477028) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488242360368) (lf 990899676335702084) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 810743599364210734) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1026919679543509044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 140752723623998) (lf 14295916739) (lf 14295916739)) (lf 114852565098911132447113276)) (node (node (lf 2214797333) (lf 126452763508822) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 8855464092651374805076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555800609) (lf 5903633724897170210836) (lf 53332555800609) (lf 53332555800609)) (lf 3260709)) (node (node (lf 55528894275619) (lf 12482723894) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228358193) (lf 1022407285298987028) (lf 4228358193) (lf 4228358193)) (node (lf 909421) (lf 1153018272770555942) (lf 909421) (lf 909421)) (lf 3375445))) (node (node (node (lf 598033) (lf 442375) (lf 598033) (lf 598033)) (node (lf 59926403915789) (lf 918828888426643500) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980291) (lf 1022418282294476848) (lf 13758980291) (lf 13758980291)) (lf 974899)) (node (node (lf 5436219409) (lf 98964972617780) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 126452293746742) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307530389) (lf 124809334456400) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 131949851967584) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 1153018271696814102) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 1022408384944848918) (lf 5033730115) (lf 5033730115)) (node (lf 1958059) (lf 7231979457584931782704) (lf 1958059) (lf 1958059)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 16912449614) (lf 3825541159) (lf 3825541159)) (node (lf 125908377182403) (lf 124804905173018) (lf 125908377182403) (lf 125908377182403)) (node (lf 16980484325) (lf 972878680488017976) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 15301640199) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 95665967775790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1044959920468590648) (lf 130306960629901) (lf 130306960629901)) (lf 8523800631)) (node (node (lf 12013756563) (lf 138547391594550) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 1080966173606936634) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348761) (lf 7969786150348663422988) (lf 53332287348761) (lf 53332287348761)) (lf 3211535)) (node (node (lf 1319055) (lf 131952938975276) (lf 1319055) (lf 1319055)) (node (lf 4094074925) (lf 1022424876948422668) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777063) (lf 1153018272367902752) (lf 131407277777063) (lf 131407277777063)) (lf 3375425))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 15435874400) (lf 15637815465) (lf 15637815465)) (node (lf 1035937878814244998) (lf 1022438072430329888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449731119) (lf 1153042463503122492) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652990688889487364) (lf 94566925910060) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155307) (lf 918833288486420532) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192781) (lf 1044938474623098940) (lf 62128917192781) (lf 62128917192781)) (lf 140753999036600)) (node (node (lf 954862087250813060) (lf 1035940073407561804) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 116554675683406) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555767885) (lf 6936768483318561112078) (lf 53332555767885) (lf 53332555767885)) (lf 3162395)) (node (node (lf 1297089471455625232) (lf 12080037940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228341807) (lf 1022420479036063758) (lf 4228341807) (lf 4228341807)) (node (lf 13282160193960348811304) (lf 140748226428960) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375437))) (node (node (node (lf 122887) (lf 98964972404743) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 783720901618548780) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 1022413883576811558) (lf 14564270279) (lf 14564270279)) (node (lf 141303419314353) (lf 972886377069412422) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11745222795) (lf 95666437734446) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 102260353220662) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 1022438074846249028) (lf 1744981) (lf 1744981)) (lf 139104127525053)) (node (node (lf 5972959257) (lf 125353251864672) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 9298239993616737894484) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401323098144) (lf 7231862348601457147924) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 704566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 846758100450377748) (lf 4228259873) (lf 4228259873)) (node (lf 892971) (lf 7010609516003201613862) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 13691297868) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 8855392013067104190508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 1022425978875985968) (lf 1663115) (lf 1663115)) (lf 2023651)) (node (node (lf 10805715085) (lf 1026919680013271092) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 7822338323837052616762) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 17181728848) (lf 121510330671253) (lf 121510330671253)) (lf 3416479)) (node (node (lf 155035032051722) (lf 1080990363332509798) (lf 155035032051722) (lf 155035032051722)) (node (lf 94905178124557991190806554) (lf 1135032458879664228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 8117414151631694954518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 56628540153895) (lf 12483280954) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161584323) (lf 1022420479572934678) (lf 14161584323) (lf 14161584323)) (node (lf 1071986468854513834) (lf 1153029268558086192) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 125358553464916) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 140752723329050) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484269) (lf 7969849227131725791292) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812062219) (lf 15435874311) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 1035923578652573742) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 1022421581634715708) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023655)) (node (node (lf 46732801155093) (lf 954865384510095418) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 954875279644983372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210304249880) (lf 1153024868095590412) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178773)) (node (node (lf 1269911) (lf 11677384750) (lf 1269911) (lf 1269911)) (node (lf 103916399665325) (lf 1022438071088152588) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 1153022670414479392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 126459138850916) (lf 3020251171) (lf 3020251171)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1153030369009254462) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 94566926172204) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 9298113875234985246772) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901283135817486237712) (lf 140750105829436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1024123)) (node (node (lf 10256777027746147745798) (lf 126452763508814) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846776247694688404) (lf 138546787385422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1567305453124878412) (lf 7010609502809062080526) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3178785)) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 124804099866638) (lf 8523341871) (lf 8523341871)) (node (lf 128108608659625) (lf 1153012775078117412) (lf 128108608659625) (lf 128108608659625)) (lf 3359055))) (node (node (node (lf 1171591) (lf 11677319173) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1022421580158320678) (lf 15638143177) (lf 15638143177)) (node (lf 1153054011731837104) (lf 140751984590928) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731791) (lf 1035923580733145134) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 131948912164918) (lf 7583703081) (lf 7583703081)) (node (lf 51133264076821) (lf 1022435875957178438) (lf 51133264076821) (lf 51133264076821)) (lf 139104060407996)) (node (node (lf 12416393367) (lf 126452897726560) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 138546787385430) (lf 3825639449) (lf 3825639449)) (node (lf 827491) (lf 1153029266679037972) (lf 827491) (lf 827491)) (lf 3162411)) (node (node (lf 125905692565667) (lf 16107044918) (lf 125905692565667) (lf 125905692565667)) (node (lf 3825606689) (lf 124804502519828) (lf 3825606689) (lf 3825606689)) (node (lf 614443) (lf 1153029267886997542) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 1384583) (lf 1105998) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 94566456492076) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140421) (lf 1044959919931719728) (lf 51132727140421) (lf 51132727140421)) (lf 1859763)) (node (node (lf 1543675923) (lf 1080962875541815348) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 954865381221711930) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 140751984681048) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761)) (node (node (lf 1269899) (lf 138547525828732) (lf 1269899) (lf 1269899)) (node (lf 855787295844221098) (lf 124807724097604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108474179749) (lf 990874387568263190) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)) (node (node (lf 88859811084653856798556166) (lf 13690994764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 990888681219424304) (lf 7584194637) (lf 7584194637)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 14228111444) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 1022418281220735008) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523751535) (lf 1153029269363392572) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 16912523388) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060967) (lf 954858786970566702) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523139599) (lf 1022425979681292348) (lf 44535523139599) (lf 44535523139599)) (lf 16577798361)) (node (node (lf 10182981059645284720644) (lf 1080966174210916410) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 112158642454604) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 1153003977508569102) (lf 1810643) (lf 1810643)) (lf 3293461)) (node (node (lf 12819030159) (lf 116559910174766) (lf 12819030159) (lf 12819030159)) (node (lf 103916332548268) (lf 1022399588314824718) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870067985174806694) (lf 1153024869437767712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 131956831289446) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 1022421580024102948) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992464) (lf 8117540274411494113342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 1080958477495304236) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 1080962874132398132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 124807321092158) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347548)) (node (node (lf 1677910037) (lf 1135023663256404052) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 1035944469373648980) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 972855590743834638) (lf 16980353229) (lf 16980353229)) (lf 3326241)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 140752723230734) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241449) (lf 1153024869706203172) (lf 15638241449) (lf 15638241449)) (lf 3490127))) (node (node (node (lf 204807) (lf 12080685108) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 7822257251347178405932) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996995) (lf 1022435873809694758) (lf 5167996995) (lf 5167996995)) (lf 958563)) (node (node (lf 3288473613) (lf 98964972421172) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 138546787385398) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 118753900298320) (lf 64327135043605) (lf 64327135043605)) (lf 1720444884832075838)) (node (node (lf 14563877013) (lf 8926511200) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 1135032458745249888) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 6789122477532624715798) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 125906229502117) (lf 12482887738) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441185969377509408) (lf 140752723279892) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1941707) (lf 1153022671488221232) (lf 1941707) (lf 1941707)) (lf 3342685))) (node (node (node (lf 1384581) (lf 1089622) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 7527082325669036064814) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1022420481854636088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566549)) (node (node (lf 5570256915) (lf 102263507337270) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 954865384040333370) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 140753059471464) (lf 47834326425623) (lf 47834326425623)) (lf 3293449)) (node (node (lf 10805797015) (lf 102266124582956) (lf 10805797015) (lf 10805797015)) (node (lf 855786745484361882) (lf 1022401787203895308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1062975421309026468) (lf 140747823775770) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277113)) (node (node (lf 783718705347707014) (lf 138552156323916) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926090784102505085681668) (lf 1022407285701640218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 1153042462697816112) (lf 7315693613) (lf 7315693613)) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 15301640270) (lf 1384489) (lf 1384489)) (node (lf 117111478853827) (lf 1022420479841370138) (lf 117111478853827) (lf 117111478853827)) (node (lf 16980517101) (lf 855785089639366712) (lf 16980517101) (lf 16980517101))) (node (node (lf 1384601) (lf 786439) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 95663954509870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 101163324801080) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 10403111059) (lf 125353251864630) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1135009369001033786) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (lf 3260685)) (node (node (lf 12819112087) (lf 11543511084) (lf 12819112087) (lf 12819112087)) (node (lf 33539064504365) (lf 1022418279878557708) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 792721500716531744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 16912449622) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1022425977802244128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 140750105477180) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 1106046) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 98964502659124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 1022435875286089788) (lf 62127843434573) (lf 62127843434573)) (lf 17248755897)) (node (node (lf 954846693886673028) (lf 954875276826345479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 112158642536524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1663131) (lf 8117288046444081840142) (lf 1663131) (lf 1663131)) (lf 3277079)) (node (node (lf 1318945) (lf 131953073193006) (lf 1318945) (lf 1318945)) (node (lf 138551150149804) (lf 1022413881966198798) (lf 138551150149804) (lf 138551150149804)) (node (lf 62129454243881) (lf 1153025968949411872) (lf 62129454243881) (lf 62129454243881)) (lf 3227975))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 16912466044) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1022438072698765348) (lf 7047094345) (lf 7047094345)) (node (lf 13577312604388730732592) (lf 1044942872669454404) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 95666437537838) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 1035926878798266420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1022425980218163268) (lf 14295916691) (lf 14295916691)) (lf 141304224653533)) (node (node (lf 3825410069) (lf 131950321729622) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1026937271729553492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555735073) (lf 6789077440436839301140) (lf 53332555735073) (lf 53332555735073)) (lf 3309861)) (node (node (lf 55528357437477) (lf 13690830902) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228358177) (lf 1022408384810631188) (lf 4228358177) (lf 4228358177)) (node (lf 893027) (lf 6936804525309719674918) (lf 893027) (lf 893027)) (lf 3424597))) (node (node (node (lf 335897) (lf 1105974) (lf 335897) (lf 335897)) (node (lf 90671650296583557193433100) (lf 8412634126500250615852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 846773493613166640) (lf 1679563) (lf 1679563)) (lf 811091)) (node (node (lf 9731956877) (lf 98965106835508) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 1135039055815114806) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237829) (lf 120954534199376) (lf 121510599237829) (lf 121510599237829)) (lf 3195139)) (node (node (lf 1270046982567772170) (lf 1135032459349426276) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550665754) (lf 138546921832544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64328477483045) (lf 6936804516513626652694) (lf 64328477483045) (lf 64328477483045)) (lf 3457327)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 1022413882503069718) (lf 5570601027) (lf 5570601027)) (node (lf 1859787) (lf 1153025970023153712) (lf 1859787) (lf 1859787)) (lf 3473761)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 1032270) (lf 7046766631) (lf 7046766631)) (node (lf 117111747322053) (lf 1022435873004388378) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 140749837041720) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 15301927012) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 837765196658720814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 140749837197368) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7986798679)) (node (node (lf 14161240211) (lf 8926511158) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 1135009369135480890) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 8117360102938608271372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244303)) (node (node (lf 1564833) (lf 138550008840236) (lf 1564833) (lf 1564833)) (node (lf 8389107765) (lf 1022425976460066828) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 7010591498306157215776) (lf 128108608413863) (lf 128108608413863)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 16107044960) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 1044959918857977888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194343) (lf 1153049060572987452) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 837764097616855084) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 1035926877187457076) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 1044959920737026108) (lf 62128917192777) (lf 62128917192777)) (lf 140753998905528)) (node (node (lf 1237015) (lf 1080976069681348684) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 1080980466318344270) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725987057749) (lf 792711605111881742) (lf 68725987057749) (lf 68725987057749)) (lf 3195163)) (node (node (lf 10805772432) (lf 102266661453876) (lf 10805772432) (lf 10805772432)) (node (lf 8523341883) (lf 1022421578547707918) (lf 8523341883) (lf 8523341883)) (node (lf 13282160193960214593576) (lf 8560262115688654241824) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391821))) (node (node (node (lf 188423) (lf 11543085061) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 6862999537914772619308) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1022418281623388198) (lf 15638012103) (lf 15638012103)) (node (lf 1153054011731837160) (lf 990900775847329862) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783705509597364358) (lf 954858787440328750) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 1135009369000722486) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995624981) (lf 1044959921273897028) (lf 51132995624981) (lf 51132995624981)) (lf 140754468831452)) (node (node (lf 5973155865) (lf 125351037239303) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 1080980467258097748) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401323032608) (lf 1153018271562596372) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227943)) (node (node (lf 88255274414891845003001860) (lf 786486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 1022420479438716948) (lf 4094107697) (lf 4094107697)) (node (lf 909411) (lf 1153024869840420902) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1106053) (lf 13691314252) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 954857687458938924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 124806381568048) (lf 1679437) (lf 1679437)) (lf 2023635)) (node (node (lf 11879456909) (lf 1026919680147488820) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026295952) (lf 918836585008037946) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 990910679573217476) (lf 17180876880) (lf 990910679573217476) (lf 990910679573217476)) (lf 3514795)) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1080990362862747750) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 1153024868766679062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 30239724199971) (lf 13690847308) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1022424877619511318) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7969885249331675054128) (lf 1941613) (lf 1941613)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 126458065109076) (lf 3825606697) (lf 3825606697)) (node (lf 8412670170696942895236) (lf 1022407286104293408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 8117423179721670639676) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885804043) (lf 15436144742) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 1080959575597367342) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 882808887701962812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249001705)) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 1026932871938097228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 1153029266142167052) (lf 14564368585) (lf 14564368585)) (lf 3195157)) (node (node (lf 12819062927) (lf 102266258800686) (lf 12819062927) (lf 12819062927)) (node (lf 139100906021045) (lf 1044959917515800588) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394278) (lf 846764696245076000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424579))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 131956697071716) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 62129856913457) (lf 972881979022901310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835723) (lf 94566926254124) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 954862085505450036) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461298454544) (lf 1022424880303865918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040507)) (node (node (lf 84023517546404981246148614) (lf 9060728910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846777897163456660) (lf 8456503374) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12839492374438441812044) (lf 1153024868229808142) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 3211553)) (node (node (lf 11208532131) (lf 12080300084) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 1022435872199081998) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145191) (lf 7010555471708161441828) (lf 16175145191) (lf 16175145191)) (lf 3408207))) (node (node (node (lf 1237127) (lf 11678031918) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 810742499382820908) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296258756) (lf 1022424878693253158) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1153054011731804336) (lf 140752253059152) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3288473615) (lf 1080959577006932014) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 116556688949302) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610181) (lf 1022438074980466758) (lf 64327403610181) (lf 64327403610181)) (lf 1720444884832141422)) (node (node (lf 14563877015) (lf 131948912312327) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 8456503382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 891794095449096212) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 99517413531813) (lf 16912449590) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010416) (lf 1022435872601735188) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 109412288176133264657432618) (lf 7010591507102250238000) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 1646727) (lf 14228168788) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 1026915281496997932) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 140749300326448) (lf 44535388872717) (lf 44535388872717)) (lf 1728691)) (node (node (lf 1812111379) (lf 1135006071070359604) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 102261024473146) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 140752723837016) (lf 48934106587159) (lf 48934106587159)) (lf 3211529)) (node (node (lf 1532059) (lf 95669054717996) (lf 1532059) (lf 1532059)) (node (lf 855787295844221082) (lf 1022395190134030348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1062977070778040516) (lf 140747555340310) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 125358016593996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336097181763) (lf 1022438071759241238) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584194605) (lf 140749300170800) (lf 7584194605) (lf 7584194605)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 786518) (lf 11879653543) (lf 11879653543)) (node (lf 56630151012419) (lf 846764697520144416) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584211023) (lf 8117459208518689669180) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 16912539772) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1080959575597514798) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 103360737443900) (lf 44535523106831) (lf 44535523106831)) (lf 16577798329)) (node (node (lf 117108257235091) (lf 1135009369605242938) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 1026932871938179148) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 6493974567954688507918) (lf 1810587) (lf 1810587)) (lf 3326229)) (node (node (lf 1237135) (lf 11677646894) (lf 1237135) (lf 1237135)) (node (lf 1135011022429913260) (lf 1022401787338113038) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1908841) (lf 7305766425083811184672) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 138553901154406) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 1022424878559035428) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992432) (lf 1153049060707205182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046280383705464964) (lf 1135001673023848492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 1135006070466150452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 1022435875420307518) (lf 5704933443) (lf 5704933443)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 116557159055444) (lf 2214797335) (lf 2214797335)) (node (lf 34638307680279) (lf 1080980466318442580) (lf 34638307680279) (lf 34638307680279)) (node (lf 139103053717709) (lf 990869989521752078) (lf 139103053717709) (lf 139103053717709)) (lf 3178789)) (node (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 1022399588717477908) (lf 12819325103) (lf 12819325103)) (node (lf 16175145161) (lf 1153025969217847332) (lf 16175145161) (lf 16175145161)) (lf 3244369))) (node (node (node (lf 204805) (lf 12080021511) (lf 204805) (lf 204805)) (node (lf 26941055082509) (lf 837764095133827116) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 1022438072832983078) (lf 5167996939) (lf 5167996939)) (lf 958547)) (node (node (lf 5435957261) (lf 98965106638900) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8456503350) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 124809065988176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544902529086)) (node (node (lf 12416458905) (lf 8456503303) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 125352782102624) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 720658409120333846) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441184869865881632) (lf 1022401787874983958) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1941675) (lf 7010609521500759752752) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 1646725) (lf 704519) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 810743595673223214) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 1022421581366280248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8389566517)) (node (node (lf 10134659219) (lf 112159112134710) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 102261024538682) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 5903597691702104670220) (lf 65426780905495) (lf 65426780905495)) (lf 3326217)) (node (node (lf 10805797007) (lf 112161729380396) (lf 10805797007) (lf 10805797007)) (node (lf 1548349) (lf 1022405085738827788) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 7010510433512864399392) (lf 1892455) (lf 1892455)) (lf 3309881)) (node (node (lf 8486285992611741450374) (lf 13691240524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 1022408385213284378) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 1153049059767681072) (lf 8389501005) (lf 8389501005)) (lf 3178857))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 15435874382) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289283) (lf 1022424877887946778) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 1153025970560024632) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646745) (lf 1106016) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 1026916379263418414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 1022435875017654328) (lf 121509793849485) (lf 121509793849485)) (lf 8523800679)) (node (node (lf 12013723795) (lf 126452763508790) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 102263037886522) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 7231916387398939181068) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 1319063) (lf 125355869110316) (lf 1319063) (lf 1319063)) (node (lf 68723570860085) (lf 846753702403866636) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 7969786161343779700768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 1032278) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 124805307826208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735119) (lf 8117540273311982485564) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 783720902088310828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 7822257255745224917044) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 990895278759051324) (lf 53331750412361) (lf 53331750412361)) (lf 15638143161)) (node (node (lf 7822230218758660702340) (lf 112159246516300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1035940072937799756) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960373571738) (lf 6936723447322287325198) (lf 120960373571738) (lf 120960373571738)) (lf 3293463)) (node (node (lf 6509830169) (lf 138550143057966) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 1022418280012775438) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 891800692518862880) (lf 62129454227529) (lf 62129454227529)) (lf 3260743))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 7527055302971760164908) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1044959919126413348) (lf 7047159881) (lf 7047159881)) (node (lf 132507192074417) (lf 140750642348100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 837765197128482862) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 1080962875072053300) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 124807723745348) (lf 1728707) (lf 1728707)) (lf 141304224653501)) (node (node (lf 5972893717) (lf 138547391594582) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 8855473099850629562452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287299617) (lf 6789122476433113088020) (lf 53332287299617) (lf 53332287299617)) (lf 3326245)) (node (node (lf 55528894341157) (lf 639030) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 1022413882368851988) (lf 4228325425) (lf 4228325425)) (node (lf 1007725) (lf 828753596270444582) (lf 1007725) (lf 1007725)) (lf 3473749))) (node (node (node (lf 598041) (lf 12483338298) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 8486421102795223040044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1022420481317765168) (lf 13758980235) (lf 13758980235)) (lf 811059)) (node (node (lf 10805715087) (lf 954862085975212084) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 138546921832502) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237781) (lf 127558583386192) (lf 121510599237781) (lf 121510599237781)) (lf 3227907)) (node (node (lf 155032951603210) (lf 125353252077668) (lf 155032951603210) (lf 155032951603210)) (node (lf 94905178124558541550600218) (lf 1035953267077333092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731139018789) (lf 828744800177422358) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 30239724216359) (lf 131953878499386) (lf 30239724216359) (lf 30239724216359)) (node (lf 97322144410151951708749891) (lf 1022418280549646358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859755) (lf 882802289357127728) (lf 1859755) (lf 1859755)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 14227783764) (lf 3288670245) (lf 3288670245)) (node (lf 125908377247941) (lf 1022438072027676698) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 7305766440476973973564) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 15435874309) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 95663954706478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 140752723574840) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 9060728886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 954875277631717452) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 1153018271025725452) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260687)) (node (node (lf 10403111055) (lf 11543756844) (lf 10403111055) (lf 10403111055)) (node (lf 8389107757) (lf 124803965648908) (lf 8389107757) (lf 8389107757)) (node (lf 131407143297191) (lf 828750297735561248) (lf 131407143297191) (lf 131407143297191)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (node (lf 126457260597382) (lf 140752723378208) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175194287) (lf 1153029269497610302) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017446539126980612) (lf 918828890909671468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 954862083492184116) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192721) (lf 140750105632828) (lf 62128917192721) (lf 62128917192721)) (lf 135255501242552)) (node (node (lf 47832447000599) (lf 9060483150) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571348) (lf 125351037239374) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725987057741) (lf 7969786151448175050766) (lf 68725987057741) (lf 68725987057741)) (lf 3244315)) (node (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 1022424877082640398) (lf 4228309039) (lf 4228309039)) (node (lf 132506789404901) (lf 1153040262600785952) (lf 132506789404901) (lf 132506789404901)) (lf 3457357))) (node (node (node (lf 319495) (lf 11543814188) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 7527082324569524437036) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 846767996055027750) (lf 14564270277) (lf 14564270277)) (node (lf 9445818464107210014896) (lf 1044943972181082182) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187857) (lf 95666437799982) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 102263037575222) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 140752723673156) (lf 46734814781461) (lf 46734814781461)) (lf 140754468831420)) (node (node (lf 10268893333) (lf 125353386082400) (lf 10268893333) (lf 10268893333)) (node (lf 3825655849) (lf 1135023662786642004) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401054597152) (lf 7231952420594004721684) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260711)) (node (node (lf 88255274414894044227608580) (lf 15301640246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4094107681) (lf 1022424877485293588) (lf 4094107681) (lf 4094107681)) (node (lf 909355) (lf 855775194034716710) (lf 909355) (lf 909355)) (lf 3178841))) (node (node (node (lf 1187975) (lf 638981) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1080958476085887020) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1022435874480783408) (lf 44535388921869) (lf 44535388921869)) (lf 2023603)) (node (node (lf 11879587985) (lf 1035926879268028468) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 8855355991966666555450) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 990910679573217428) (lf 1022438076188426328) (lf 990910679573217428) (lf 990910679573217428)) (lf 3547567)) (node (node (lf 1269907) (lf 126452897923174) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 1135033558391292006) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 855766397941694486) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)) (node (node (lf 56628540203047) (lf 116561923440716) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 1153030368069730352) (lf 7584194661) (lf 7584194661)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 131955623329876) (lf 7046832169) (lf 7046832169)) (node (lf 8412670172895966150788) (lf 1022408385615937568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007367613317292) (lf 1153025970828460092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885902347) (lf 16107217008) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994343) (lf 1135002771931119662) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 1022424880169648188) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17249001689)) (node (node (lf 10182981044251920580612) (lf 1035930177802911802) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 1035940071327055948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368537) (lf 140746884251660) (lf 14564368537) (lf 14564368537)) (lf 3227925)) (node (node (lf 1269903) (lf 112161863598126) (lf 1269903) (lf 1269903)) (node (lf 139100906021037) (lf 140752723214348) (lf 139100906021037) (lf 139100906021037)) (node (lf 8781695141208057757862) (lf 7969840204539308245024) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 138553766936676) (lf 3020251147) (lf 3020251147)) (node (lf 5436416071) (lf 846766896543399972) (lf 5436416071) (lf 5436416071)) (node (lf 62129722695761) (lf 990896377800818750) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552868493) (lf 1026915281966759980) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 1026919677798645812) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 1022425979815510078) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1007675)) (node (node (lf 83573018345606) (lf 1026937272199315540) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930791) (lf 126452293746766) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832804045) (lf 8117423154432903200782) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 11476967587) (lf 12080382004) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 1022438071222370318) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175145189) (lf 1153018272636338212) (lf 16175145189) (lf 16175145189)) (lf 3440975))) (node (node (node (lf 1368199) (lf 11677319175) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 918828887084285996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 1153054011597586608) (lf 1153042465382170712) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5435957263) (lf 95666438127662) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 126450683002934) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 1044959921408114758) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 131950455947360) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 1035953265466703968) (lf 12416622761) (lf 12416622761)) (node (lf 811075) (lf 990873288056635412) (lf 811075) (lf 811075)) (lf 3391789)) (node (node (lf 125905692598437) (lf 1032246) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441185969646010400) (lf 1022438071625023508) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1958125) (lf 828759093828583472) (lf 1958125) (lf 1958125)) (lf 3342681))) (node (node (node (lf 1187973) (lf 14228185172) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 1035922480751755308) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 140752723509296) (lf 51132727140365) (lf 51132727140365)) (lf 135255098540210)) (node (node (lf 5570207763) (lf 98964973010996) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 1080966172667134010) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1044959922884509788) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 12550627475) (lf 98967589650476) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844155546) (lf 1022398488668962828) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1062977070778040484) (lf 1153018271965249562) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178809)) (node (node (lf 88859811120685952419553286) (lf 126457528238156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042054213) (lf 1044959918186889238) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501029) (lf 8117540266714912718896) (lf 8389501029) (lf 8389501029)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 15301640278) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 1022420480244023328) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 1153030368875036732) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 1032197) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 95665968119854) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551622) (lf 124807186874428) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16577667257)) (node (node (lf 117110136283283) (lf 102263507894330) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 1035940071327137868) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832787659) (lf 7010483402019495477262) (lf 14832787659) (lf 14832787659)) (lf 3162391)) (node (node (lf 1564823) (lf 11677728814) (lf 1564823) (lf 1564823)) (node (lf 138551150198964) (lf 1022405085873045518) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243941) (lf 855771895499833376) (lf 62129454243941) (lf 62129454243941)) (lf 3293509))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 15436071014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286981) (lf 1022425978070679588) (lf 5973286981) (lf 5973286981)) (node (lf 111225344864161882050265136) (lf 891820483728162884) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918828891447050372) (lf 94566926499884) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 98964503003188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 1022438074443595838) (lf 5839151171) (lf 5839151171)) (lf 14020088513050675216444)) (node (node (lf 3825410071) (lf 116557293273172) (lf 3825410071) (lf 3825410071)) (node (lf 30239992635415) (lf 1135023662652194900) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297895628) (lf 140747018469390) (lf 138553297895628) (lf 138553297895628)) (lf 3195173)) (node (node (lf 12013887651) (lf 138550545711156) (lf 12013887651) (lf 12013887651)) (node (lf 12819316910) (lf 1022401787740766228) (lf 12819316910) (lf 12819316910)) (node (lf 16175145129) (lf 140748494864420) (lf 16175145129) (lf 16175145129)) (lf 3260753))) (node (node (node (lf 204817) (lf 12080701492) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 837764097147093036) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214723) (lf 1044959919260631078) (lf 5302214723) (lf 5302214723)) (lf 958515)) (node (node (lf 3288604689) (lf 837768495663366196) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 1080989262411497526) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632852) (lf 118755510911056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249050865)) (node (node (lf 14563942553) (lf 9060728928) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 1135033558256894048) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 6936723451720333836310) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 8412490009117514285188) (lf 12482953274) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 1022405086409916438) (lf 1597507) (lf 1597507)) (node (lf 1958115) (lf 846773492338098224) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 1253521) (lf 1106006) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 810743596210094126) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827885064449117683724) (lf 1022424879901212728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852564565)) (node (node (lf 10403094675) (lf 116557158711350) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1026922976333529146) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713788998) (lf 639588118269378572) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178765)) (node (node (lf 12819112091) (lf 11543363628) (lf 12819112091) (lf 12819112091)) (node (lf 4094124085) (lf 1022407284762116108) (lf 4094124085) (lf 4094124085)) (node (lf 65427989127207) (lf 7969741125347505913888) (lf 65427989127207) (lf 65427989127207)) (lf 3359035)) (node (node (lf 1035920284480454790) (lf 14227767374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 1022413882771505178) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 7010609525898806263864) (lf 8389500973) (lf 8389500973)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 16107044942) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 1022425977399590938) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 891813886658396216) (lf 16175177901) (lf 16175177901))) (node (node (lf 1646761) (lf 15301910628) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1135002771930923054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1022438074040942648) (lf 121509793800333) (lf 121509793800333)) (lf 8523800663)) (node (node (lf 14161207443) (lf 131950321729590) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1026922978078392378) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 792710505600253964) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 12819112079) (lf 126455380754476) (lf 12819112079) (lf 12819112079)) (node (lf 68723570860077) (lf 1022420478901846028) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777095) (lf 8117360113933724549152) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 15301640288) (lf 12416589993) (lf 12416589993)) (node (lf 109964519030918) (lf 1022435873407041568) (lf 109964519030918) (lf 109964519030918)) (node (lf 8523735087) (lf 1153040264479834172) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 810742499852582956) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 837768495193604148) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 1022438074309378108) (lf 62128917192783) (lf 62128917192783)) (lf 140753999036632)) (node (node (lf 954862087049461892) (lf 1026932874152804428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 9298239989218691383372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 1153012773601722382) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 6509830161) (lf 11677974574) (lf 6509830161) (lf 6509830161)) (node (lf 4228341815) (lf 846754801915494414) (lf 4228341815) (lf 4228341815)) (node (lf 13282128667113555558440) (lf 7969885240535582031904) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342663))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 783720899605282860) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 140752723410980) (lf 13490512069) (lf 13490512069)) (node (lf 141303419363505) (lf 1153042464039993412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96216999387275) (lf 918829990421299246) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189365801) (lf 1135006070600597556) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728659) (lf 1022435875822960708) (lf 1728659) (lf 1728659)) (lf 141304224522429)) (node (node (lf 3825475609) (lf 9060728918) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1035944470984310868) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 6789140490831622602772) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 14227767350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 1022418280415428628) (lf 4228325409) (lf 4228325409)) (node (lf 893003) (lf 1153022670817132582) (lf 893003) (lf 893003)) (lf 3408215))) (node (node (node (lf 598057) (lf 12483354682) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 918828890439909420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 1022424879364341808) (lf 1663171) (lf 1663171)) (lf 111830139851395718072385586)) (node (node (lf 11879456911) (lf 98964972765236) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328744) (lf 918836583800078394) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307415701) (lf 17180680272) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 155035032051730) (lf 125353386295396) (lf 155035032051730) (lf 155035032051730)) (node (lf 94905178115550791936065562) (lf 1080989263351119972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 64328208785445) (lf 7010609507207108591638) (lf 64328208785445) (lf 64328208785445)) (lf 3391797)) (node (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 846759199962005526) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 8117450194722365145136) (lf 1663147) (lf 1663147)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 14227865684) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 1044959918455324698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980484301) (lf 855787288662622268) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 15436128358) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1026916379263615022) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 855787289937690684) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575)) (node (node (lf 1220629) (lf 918836587491065914) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 8855392030659290234956) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 7231952416195958210572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326223)) (node (node (lf 12819062935) (lf 98967723868206) (lf 12819062935) (lf 12819062935)) (node (lf 68723570810925) (lf 1022435872064864268) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 7969822190140798730272) (lf 135805189808295) (lf 135805189808295)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1032288) (lf 3154485291) (lf 3154485291)) (node (lf 126457193447558) (lf 1022408385884373028) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 8117459209618201296958) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 954857687928700972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524477583) (lf 8855392017465150701620) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 140752723607612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140753059381432)) (node (node (lf 10256632912558071889926) (lf 125353251864654) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 828761849185206420) (lf 131948912312398) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718556749) (lf 1153018271159943182) (lf 68725718556749) (lf 68725718556749)) (lf 3277083)) (node (node (lf 2617548835) (lf 12080234548) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 1022425976594284558) (lf 8523341879) (lf 8523341879)) (node (lf 15638257893) (lf 1153042461624074272) (lf 15638257893) (lf 15638257893)) (lf 3490125))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 8412526040109193527340) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 1022420480646676518) (lf 15638012101) (lf 15638012101)) (node (lf 1085498367919587504) (lf 990910671452045392) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1140973581) (lf 1026916381478387758) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 6443089974) (lf 7583703085) (lf 7583703085)) (node (lf 51133264076869) (lf 124807857963078) (lf 51133264076869) (lf 51133264076869)) (lf 140754468700348)) (node (node (lf 10805780631) (lf 126450683084807) (lf 10805780631) (lf 10805780631)) (node (lf 3825655833) (lf 126450683084886) (lf 3825655833) (lf 3825655833)) (node (lf 1859683) (lf 1153024868632461332) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 99517413499043) (lf 15435874358) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094042145) (lf 1022425976996937748) (lf 4094042145) (lf 4094042145)) (node (lf 811051) (lf 1153025969352065062) (lf 811051) (lf 811051)) (lf 3211609))) (node (node (node (lf 1253511) (lf 638983) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 1135001672419639340) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1022438073504071728) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 1204243) (lf 1035926879402246196) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 918836587021303866) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1044959922616074328) (lf 972894631594852500) (lf 972894631594852500)) (lf 3383707)) (node (node (lf 12550627467) (lf 1135039056419192944) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 124805308178464) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 972859988790345750) (lf 130307766132901) (lf 130307766132901)) (lf 3424567)) (node (node (lf 88858040197222780681601030) (lf 13690912844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 124804636737558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389533805) (lf 972874282441506864) (lf 8389533805) (lf 8389533805)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 138552693194836) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 8117450201319434911804) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 16107233392) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 8855392014166615818286) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 891816086956720188) (lf 44535523139655) (lf 44535523139655)) (lf 17249001657)) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447603) (lf 1080976068271849548) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311240331416) (lf 1153042460281896972) (lf 119311240331416) (lf 119311240331416)) (lf 3277077)) (node (node (lf 1564827) (lf 11677581358) (lf 1564827) (lf 1564827)) (node (lf 139100905971885) (lf 1022398488803180558) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076843046387410583718) (lf 8117414157129253093408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205))) (node (node (node (lf 106501) (lf 3506557) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 15301853284) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 1022420480512458788) (lf 5973286983) (lf 5973286983)) (node (lf 62129454063665) (lf 140750239694910) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 1035922481221517356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458745999) (lf 1035926877187604532) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 104460249071678) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 1253401) (lf 1080980467727859796) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1080980466318360660) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353237) (lf 1153030365788028942) (lf 16980353237) (lf 16980353237)) (lf 3277089)) (node (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789388457) (lf 7231952429390097743908) (lf 132506789388457) (lf 132506789388457)) (lf 3457359))) (node (node (node (lf 1630343) (lf 11678048302) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 1080958476085542956) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 124805710479398) (lf 5302231115) (lf 5302231115)) (lf 974965)) (node (node (lf 2214731789) (lf 95666572345390) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 131948912230454) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995510293) (lf 140752723689542) (lf 51132995510293) (lf 51132995510293)) (lf 1720444884832141374)) (node (node (lf 12416393365) (lf 8456503301) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1080989262411497568) (lf 12416622745) (lf 12416622745)) (node (lf 811043) (lf 140747421122580) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 125906229469349) (lf 112162668904506) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441185969645944864) (lf 1044959918052671508) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1941731) (lf 7969822198936891752496) (lf 1941731) (lf 1941731)) (lf 3195229))) (node (node (node (lf 1253509) (lf 704517) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1135001672554086444) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 846777891659677752) (lf 51132458639373) (lf 51132458639373)) (lf 8389566565)) (node (node (lf 1812127763) (lf 98965107228724) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8855392020763685584954) (lf 3959840803) (lf 3959840803)) (node (lf 65426915254295) (lf 140752723869788) (lf 65426915254295) (lf 65426915254295)) (lf 3260681)) (node (node (lf 12550627467) (lf 11543167020) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 1022399588180606988) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1044961022799544484) (lf 1153024869035114522) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211577)) (node (node (lf 127005338427555) (lf 131955086458956) (lf 127005338427555) (lf 127005338427555)) (node (lf 55531042086981) (lf 1022405086678351898) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 1153040263674527792) (lf 7315693645) (lf 7315693645)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 15435874390) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 1022421579755667488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 972880879511273532) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 1089662) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 1026916381008625710) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551566) (lf 103362348056636) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17248887001)) (node (node (lf 117110136316053) (lf 102263642112058) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 1080976068271931468) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728715) (lf 720654011073822734) (lf 1728715) (lf 1728715)) (lf 3211543)) (node (node (lf 1564815) (lf 125356003328046) (lf 1564815) (lf 1564815)) (node (lf 138551150198956) (lf 1022407284896333838) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498665) (lf 7969849211738563002400) (lf 57731273498665) (lf 57731273498665)) (lf 3342661))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 138554572243056) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 124805576261668) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 8560181070686570725444) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891648401540) (lf 94567060717612) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 8855464075059188760628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1745107) (lf 1044959920871243838) (lf 1745107) (lf 1745107)) (lf 14020088513050138345532)) (node (node (lf 5972893719) (lf 9060483158) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 116556689047636) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555800657) (lf 8117540248023215046670) (lf 53332555800657) (lf 53332555800657)) (lf 3227941)) (node (node (lf 1351717) (lf 12080627764) (lf 1351717) (lf 1351717)) (node (lf 4228358201) (lf 1022405086275698708) (lf 4228358201) (lf 4228358201)) (node (lf 8855486620552901755048) (lf 6936768496512700645414) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342673))) (node (node (node (lf 335889) (lf 1089590) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 918828887218683948) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214667) (lf 140752723427366) (lf 5302214667) (lf 5302214667)) (lf 974947)) (node (node (lf 5436088337) (lf 918833288956182580) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849681) (lf 125352782102582) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311307530437) (lf 120952923586640) (lf 119311307530437) (lf 119311307530437)) (lf 17249042672)) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 33539064422427) (lf 126452293746784) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859747) (lf 747680006884605974) (lf 1859747) (lf 1859747)) (lf 3408175)) (node (node (lf 8412526037914533249156) (lf 12483035194) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 1022407285433204758) (lf 4765294659) (lf 4765294659)) (node (lf 1958091) (lf 1153024870511509552) (lf 1958091) (lf 1958091)) (lf 3408225))) (node (node (node (lf 1384593) (lf 786437) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 810743598894448686) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 1022425979412856888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852564533)) (node (node (lf 12013707411) (lf 8926183478) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1035930175722487866) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788950) (lf 1152999579327774732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195149)) (node (node (lf 1319067) (lf 116559775957036) (lf 1319067) (lf 1319067)) (node (lf 4094124077) (lf 1022408384273760268) (lf 4094124077) (lf 4094124077)) (node (lf 57731273252903) (lf 6789194540624220913696) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 1035923583082487942) (lf 704590) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681115943860034904068) (lf 1022418280818081818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315497005) (lf 846777890384609336) (lf 7315497005) (lf 7315497005)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p32937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20543db4fd587620eac4624f3d9e7a1df27e9c8390dda0f4a794c6b11e521aea7d1c4d51f453f460f182ba8fdf07143f74fcf908e3c9a7e6cf651f8d1fbe2fc85510cfe0e2417883490ad60c4c3b5c7ef102a1daa7e5c23306fe3d627e4c03f00860b6c11f82868eaf1fb441387569f6f0b247db4fc785e20d241a04fc58bc2194274dce9b0ccd1d7641e875c9f87081462e4fa19f4201a27e0c2ab05660de27dfc0691f4202ba7dec03f008619342f082869f7718ac2c94fb98a523a1a6e8c041008a13bc27885030a4e151a6d8c551008601146d885830aca37427dbc22f053d15ce2ac85728feb1fd441387b48ae716d42b94fb5902a1fba7d9c61f0b011bd641286f500d11ce63df81a90f0e1ce27d8c2f515b53e3e0348f8f038d3ebe3f6882710653eb60a880889f570ab40fd4fa99f2a3e4c3554fa78f9a1c76414871c9f27056c7c9481d906220743334f9983523e643904fa39f4604547d2c7cf0e2720ac3894fa3887a14427d0cf970de53e7e07881308dff10745af416982d21bfa7cec34310821dbe413876e903f209c40f86668ecf20c43b347d1904a1f427cdc7310e0f20a43834f99904a1cd2565c3ab075e2b2a7cbc82b0dfd3e560ae8f9381da02227c8c06903923e3e39e86f29f1b144437bc0690dee1f4a7c5c1490a8a3e1603484b51f0a1bd27c4c4410292151428884b51f0f1f447c2c8250f753e0e17180889f030c1c1ac4f7f80a20b0a39fc8250e7d259e4b2896701113df673183d29ef7057c0444f7985b63dde31682be9eeb04f40a584fe9ee70fb421342459ea214942f484c7098a091412080329ee30fb41f384ea9edf17f41c686be9edb1ad41da87e49ed714dc36547c9904e1f227b4c7e70f713d9e3c887849ecb1dc47b1c8150fed3bd635a83b51de93d8616482a09ebf20ec3be8f5d8d661b5433083609eb73a4c4164f598d6a0e9c77a4f579e2617a27aac5f31e051ec641e87b08b0b154c2c24f538d0a187c3694f518bc619bc2924f4f883a16027a6c59d0c753d2e0b983749e93189c36c4f47889e022278ec463097e14d42924e5d9cb60ddc72e83011e391ca641487289e8b1bdc0344e5b8bce09341278e5a8ef71f6c3bd42a5867a0a92377c6ef0ea5202630c86d28ba720242e94f438d621a1c36b46e98dd220ba7a0c4a30c7d3cfe33b8f3d8dde20b435d4f3b849217a279cc40d09151b6635986d89d1b3a343d847e58d121b5a375c6eb0fc93cde30c8f358d121b4a799c17306ed3cc628284fe85d31304261803285cf0ba403f82e69e5f17ec7954f2d8c4e1acc34483b90da93cae35986b91e533bf4793c6b30d0a187c36a4f25843e08642ba4f238ab6157c0fd48058dde20142e94f218ba620b441e88049e3f181c768828505b607ea78ec30308d2119c019446588ca11840194f1b872a18441424f19855a0baa78bc2cf0c753c5677c88409e2715742af80329e231a1c3694f0f906a1eb640a87ac82df05ac0b780329e1b18ec785c82f1062203a784ce6110193b263098ec89e0f1864782c6b30da93c0e167863e9e0309247774eff8ab218242ba4efd9dd620ea774c6b3045e3ba277dc3cb06813be641387f49def08dc14f4807900e174a2c2c41d0b093ba61d882c90db63ba414f4ef585ea0d82779c5c90ba218fc149849e9de312e427e4eef82e60de2369c6b30da53bb611b82cd053d3bae41e882c8ec720543b14ee98ec620544214ee783f218bc0fe46f790161bda2c4c3e708510ac602a8589056207ea772c043043206cc0ef4ee381da06aa770c05504360ab40fc40b7807e09ec05b4edf8e2605a6415873282cf05a400781669dbb040407f86749db70bec1b84ed98082055c0444ed78b16112c75d458d8ab616342f44ed583660772769c5590aba1042768c21b04320a12767cc23086a30921f5c3eb084d3b3672c8ecb08560f9c2454ecb888e122a764c2430bd13b1e0af84511d893ae611f8eb89d77015475d4ec580aa08740444ec381fa0482760c0fd02ae048275fc23f0c263af623185e89d7707f4018842a9d7318bc15e4eb780ae112c0444eb585023aaa759c33106b13ac619183589d5f03f419381209d5b184c1424eab807e02da39ec82b0e793aa610c8055036607f2753c055043607fa752c013000e0004034841f0de21e8641487a09d47090c145828506ee026407580b89d4318243664e9f9d3a1b0440dc82d0dde1df440d83610b9e199a74ec5c30b92199c1b08e9b903e209c3c04e9980fa145a74bc4b90a0a13f274ac16d02e200ca749c83d0ef93a4635982f50d120da473986d49d1f39f42a34e8d907a1f72745c4a108ae11fa735c5510cfe17e47354e8985f60cc2743c5050a8d3a162ac85729d07176c3684e81837e0b141324e7f88c614923c7c60f0da11bb6376878e9cfb39843ee4e7b8d7e17241b04e7983b239de2ac840d0af139d633d85fd071e1aea737c4bf0a4939a63598e748eff1acc73786ef105a39a43bf86e9107e39d636b86d90cae170435d4e6986c619747344e73907e39c6418877e9cdf1acc3be883b06c6198436b4e6d85e60d82735c1c50ad939a61b285c90d75399e3598627045e1b542e9883f100f20c44034e658592189c1d883d30daa398e3c48e61907a20ea72fc6eb10893976292867306ed396e29284c5098e00ca72cc3eb085d395e22b841d0939) (ReplayFast.packedGroup 6 0x2b2054c037015102ae01b80aa815f00dc0574133809604ca098c04b026104be025812e822f00e408b40c38092030a062c049018907c602681f083e701340f941ef809a07ba08cc03902310ffe01e83fe839b00ec0e641f5809a07d208ac0390229108602784208847013c211441f809e107a212c04f08491b5e35986d68b07154c2c1475590621d523d5c8310f551f6e41887ea8033202c00c479b90161e6a3a6c80b0e991d0640587408e07202c381470d90161c323dec80b0f791e9640587a48dcb209437247a3904a1ffa3ccc8250f311d2e412874a8e4320943904715904a1c523c8c8250f451dce3c887728edb1e443b6475b8f221d6a3d7c7e70f5d174e40a85d28fb3205440943e5904e0f923b4c8270ed11f0e41387c28faf209c3f647878f0e1f623cfc7870f3d1f563c388028f7f1e1c3ea47a78f0e1efa3cbc7870f4d1e4e3ed88008ecb1f6c3b2474f8fb61d3a3a1c7db0e851b8e41586e28ea320ac3eb474790561e5a395c82b0e5508f6414823c8dc320a437046fb90521d1a333c8230ccd1be6410866687cb1e4c1f2423d8ea208f2034c6fb00d11bce37c80688de31bcc03446e78de201a200cc6e700311b9637280188dc71b8c00c47858f0a1e444238f0486c31ad41b043698d6a0da21b1c6b506c50d9e35a83668d731ac435c46c18d621b0235fc6b10d7d15ae2a8856a8adb15442b64fbb8ab63eea7b9c0571ee53de611f8f788563086c1584ee780aa3b9a05bc0eb016d3c962ac8f248b13015c2c44f1b84863c6a7f9c6251e21396602b8e5887d7015c1f54ed584323b52760c0411d813b5e10f8ed69d87010476141f980aa07e20fdc05503f507f602a81fc84030154100442f80ae10ba214c0570851109e02b8426885b015c21641ff80aa07fa0eec04303b93fc629c878e817b00fc05e40b9807e02e21f7c55d07dd049e020812682470104091412180820482065c051019516662ad8598826b014c09a40bb807e02ea05fc03f017d049602081249f93010409445758ab215d22bbc5590aed165e2ad85968b2b156c2ca45938ab6164a2c8c55b0b21076e02181da83bf010c0ef41e180860782208c0450821103e022840e882b011420a4413808a104a73ac6b11ce915e62ac85789b37010c6cd45738c0215ca791c6071f913b4e02a8f229a070114769425984ba096468146e18dc20062051c0a30bd13fbe03481130e261bca215c42b0aba0fb433a4fed8cea04347f44feb9b32388c2a28e269fd317947f44fa3828a00f47d14fe98bc602947894e5f9b3238041e88dde8f73187c2c146db8d66189424f86db1cbe1ee27f2c6690d4d3f8e028805505793f862fc81c504c93f7e2af85e503be0a1a7edc4570942127a7e7c5150d553cf60ae81aa9e0319b4775c6a70d52057c1ac4e3b897e19d26cdc0710046077a68ecd9b1a3a126c6ce4e2d84660ed477a87850f223f3a6e7c6b11e7920f62a986230d1a20f26e3c677123b08dc41dc3b7107520f60f685829077189c3bec6b11c751bbe377877c905f19dc2fa86bb8d621aea3fbc55b1fb501ae0358fc90c5a226402285730fee20ec417883d122622d411983ab12063bd43c28791108e3c9c4af890b8b66192a41ec899105e01ac7e487f7008a15cc2fa8677121620f4447c3af075623e241ec83b0d6217d433b86bb105a20f43be8043008a3ca46dd888f0b6638b2485cfc910761ac435d882d107a1df40228573074a3ca4447855b0d22373a447c83b1fc222dc7e58914905f22640358fc90fee20ba41dc38d070222aa417c6b1008a15cc48e8965117a242c1c085f50cee3cf47e547f79b8e01ac44c82490fee227c41d82fb1e02010c17d8041065e0d1c0228573074a221c35885f50cee1aec794882f10621e2c1e982c51dd6223a41dc89900d6371c44f82490fee01142b988e90bea19dc41d869111da3f8c46c483b913201ac6e3889f04921fdc35880450ae623a433b85f50d7620b441e883b00ee01e446c8359075e1aa479385b311d91d6640a87589b8f01ac03b830700f20d6444c838b1f920e8c6e34f3f875e22a26e7c62d0b66164c1568eea9b8f010402186d59b72353c1868e0080d71b5403588528fef00fc021837b071a3f9c3fb406b80d601e4791855b10be3f7c62f47f78516229a36ac899008a15cc6e3889f0fee01ac00e80791faa07e41de8fdb1b9e1b5446788c511a217d433b83811e511b5636a8381122a07b447c46d58c4e1ac47f0868903da1b544af883b0bea3cfa3fbc89f008a15cc035801d00f207e47ed87f71b630ebc1d888c28fef01ac03c801d03f21fdc46788d1118217d433b8fe706f63ca23fbc6b10082010c3fb88ed120a0bec7f38689065e0dec1c883471cca22da3fbc6270d0a3c9c42188150fee36c47f3837b1fc936c647488d903da36c27f3c04100863a227f2cf27108620543fb86850c4e3f840f68db1110d3f8648186771fc1371e44c80450ae601ac00e807903f23f6c6e3889e9cc7398c1ea4dc780ee0c1c03c835900d601e400e81f90cf60e2c6e388cf118623442fa8fe3875e3ca26e3c38b0cf60ec47f083491fbe371a7f0c903120a17d47944fdf83da223a7eec2371eb11af635886bc9cdb08dc7364fdb8b661a447dd4fd984de17a27ebceeb1ebf078c162829e9dd716cc315864c9c771aec7758f5e9c5b38ec2b28e2c8f6f)) (q (ReplayFast.packedGroup 6 0x186453d91479e121b4a8a2c2fb074a0dec0b98372a277140c30c86d9108a1bac8a08995226e44ec8a1c1731e3929ee25f899f0ab23dbc2cd91310c720bec2538a7aa28312a42968546a27717bc89d913f0d7d44ee89b85ef0c3214b489d913f8702264a89dc6bb0cae1974782883f1ce244ec4c9513d881a13c289dc36302c23c744ca513987021afa89bc5ef226d41263069048a26f44cc4cc51359e1218e2899c52b0cf21ae2083c5bd00d60222082c105020e44c634c8674a25f0a740f7512d861a071a895c1510d3a44a609a8107020a19d2893c7970e1d449688b86e6a09703c408b4495a09616fa246c4950bb21232244c489090a17a239cc0df0e7212ba891c301049a0dda890c1550245447e3a1879ca23b15fc0f8511b8c1a15d288cc0df0e6a06a288bc71d025d445601b80db0dcd444e06b8037009603c4888c6f10e2604523b2c32702490b56379876505a9443e1d883a9075a2b322d2c04d007606bc87d81f10df61cec37385a5039144361fc910b8f3e1c12884c12f002a07ba883c15b03554416225842ca20702040d551018baa177c24850ff8c26415a87ec78907a943ee01d85a10b3a3e4287cc0e91e793c362f78f0ca1ef10e437a50f58bde19ec1c586ba8f1b1f643c650f38bb2179c14250f18c221b42877c20f0076012c09e8f44a1db137c33a50eb88c61242874c7150e15439e2b884128213042433a50e581e20452871c1b703bd43861908120a1bf3b7409150dd843207e286dc70101594366089800f0151435e209840f0c1615d286ac0fd0245434e0798114a1a3026405c47198e861c62867c339035e07ca866c3e70b1216bc20950cb811a031405590c99f2e1c22863c11320e204c2862c4e50245430e07b816502621c8439650c1811e02a40b287290df93d767308e931eb942fe3c587891ce239847ae50bd8d6a42e485dc5d30f06210c7ae50b98cbe199485bcf05216b39cc1b050b38442077a786cf0d0d7142c611181dca15f0bc4856c349062542ae33c852b0d793d1e0228f46a1531ffc7ad8fcaa14f296c1c68b02a14b3a6c40a46618cc20d82851c0f7025d428606980d11b05427e04880c49a37037c06a8d1a9a9300e401e803b1a91427631382370ef9426e2208ce4a133334462c857f19dd425e2b28a26a12b03543a186f2a1271bcc3c985aa9b0f361c6fa85451be1202e3428f271e2a202a848c10d006516262238588a11f06bc0e3508d84ee0772845c30f187e31046098c3b0a8a3e8a844cbd7061e3112843c37d071225e2842c2b301ce0b92841c6771e55292e1c683810716292a840c045007e123a83fc6d920fb39f42a5507b82b23f2283cc24306e941de77e86be9d5f3abc15f507581d202fa839c11320e31c4c38f506f8c4e3c12836c39305f61b342ed8376a0d708447a250558bee4152834c2f306fa0d8a833c37b13ca419c1b1839705e626ea833c9e520562622832cf450fa61432831c611072a1b3257ac5fb0d7d0d0e1a482f106852bb657a84a115d9418630886cc957f1a0455f8aaea0bf071433f856a957f19f455f505d870a205282dc23f0511416611f82bea0af08fc2f4505587ee15b2829c1d90661414635c8efd0dad413e04b8032a09b17f435c504b8d221662824c1d90ae9411e0f6829ea08b3c5441e4f659eca0d02821c2fb06e5410633d86bca07f1bd43854f3189723cc281ec2f506c540ee074848ea0731db43334f5782ee05d41b78f56a06f0204208503585920f4a819c40509d540c617d832ca05f0764816c60d0af140ae1bf823306c940a641f86e90d71409e2fa86770d7140961218edaa0470934127c24f05d1408604d8eaaa03f073c14250098d22402280ec6790d0e14143ef8548a03716bc7b7501987d2103a80bc5fd071a1aea80ac7910f751f7e3ef87dd0dd23984809c6b90b821b4a808c59b082e1642804c5af20113ce62318f38a01316442cb85d50c5e3c96792900903f1403e25f84eaa01b3bf435d500b8c5e1642804c1b30ae93ba61f38426906f14b47c984a11dd220da3e2c5f70a0a19f425c852907ee136c23c87ad0f89031e12580c7057d401e0ab8358a00b0c6c09050038cf23e4a800c3f90f3e01a27ffc44908961a9a7fec6091d093fee35484510d553fe611585be9fef089c1ac4ff58de61d3c0f74fdf82ae04826d5c2f306c535f66be857f1b553efe76e81208f6b17dc3da4fb383b20caa7d5c4bf0a6a10342754f9f8dc61c22099c1330e3a1b9a79cc60b1e713e4e2968f898bf61ae27b7c60b081a3a127a7c60f0a721b2a410c4a110413c7e179881e9de7183c29d86ca9dd31bac2a34e878a563a1a766c53b08253ac611485be9d5f039404447b587ee15a2360c5f50d810da611b836889fb1ed43e484fc9d3f1b843734e9d806e3efa748c6291de539ee3588e9e9cdb1ac473d4e658ab23f7a72bc0551e3d17162e28e9c90631acc732482b81be3e22414c68b1e9d209e3138ee8904b015c7664823876a3a42410c6211cad1ee62a987b8902b1ad4736481380963e7a405c5531f65200e02a8faa9003089c7c947ff8d623dba3f6c15106b11f9635987e4825300fc09447eb82ae3aba3f3c2231d610d9635a83648ad315442b441138072044a2c0c5530b01072601d81c8839700ec0e541c78076071a1fdc03d07f50fe601e83f887fb00f41fe40ad806e) (ReplayFast.packedGroup 6 0x46de1d58cc0a35f19a48d58f3d0d5512568dc855b236e157421486110d960e5c29c91bb092a179430891af05ae088c14344958ab219a42ee85e50ab6157c0ef828710060b6c24a8eeaa37746e48db83970cd217742f28611007e09ec7f18651237602e404b82bd237a467c0418eeaa37b46dc0448ec5235d46ee33485590ab601fc2df8eeaa3730e541de51b7872e19a4042808706b23fea7ffc6691ffd46ce0b891b2a36b088c0ef51b382da3c4a8d7c6690d5646bc35451b19832304c1868bbea35f01fc1148f3d235b30b464683d118e946ae8cd9106a3530b6c32651a7872a277a8d2c22b06b1468e07e91a181323c4a8cfc5590ab6467604280830b7d466e03f80ed01d239928ccc07f0355465e272907aa32b0e9c56d4ebb907e39c48348d1982c214922c7c04b0b1e346269bc6f70a15349e2ea85db057d163e5dc804f009a34dc6938ebb0b16163c353912b0d5146463068e849d770134693804f1a6e46440fe802d1d7604d28c9c153026946460278d37010e020c214802f0269463e07d8120a31b0f9c209518b8e661c4c0894ebb810a020c75d5189843a07f28c3c0fb029a04d28c2c0eb1d5536fe14e8dbea307055409051818c260a2a8bfc1591d8545ee075848ea2f31a5c33a516d8c0a45ae0748490a2c703b479e51538d123c128a0c38b2155195632a899a921718ac4854cf1871620ba645c4ef090e13b253cc70d0e5d215630183930d9919564d3865508121a1c8bc899d0da620fc374916b06f621544d28f93215626548a1899890ab45e453c89a30c061b2c42a84b922a521568bc8a791346180c4ce86cb0a6e26642828687133a19543699179107e1ba48b58393131e458c3438655133a1b4c420840922f220fc374916b0726263c1ca897314f2268c301837b0ed21acc42a881f0626322c67886a5228121568bc8687133a1954369883f0dd245ac1c98855131d45ae53c89a322d6269430186cca2d705cc8bd916b048645b28b5c37705f645aa8bed00d0da545e634386550da6210441f86e922f2267434386b3081205cc8be89a51f261ae435e89950b8617f41bd8f1d12e6266412184b906ee0bbc40f517d94f21b744d15179933a29e44d1885310ae149c0b98e5d06f645e48bdc4091f2642ac4ca8f1d133119564d38625132d194e32a85d50ca520a62a98828a2f31b744d24a7994f2269a8bbc6730a32148472d8378a2eb1f6478b51738dd243d28b8d0171e163c5a8b7c2cf18e9169610885a4a2db0e344b9516b8716263a8b3c5211cb944ee22b849c94f3267489d86190da620fc3748a79134a210c3ec87ad22ce45ac4ca84a90be218fc16282cf12e6184412182890da2029c2938e8b132d45ae30c86d310861f6441f86e914f226948b38ff0a2d314e43685167872a25cc16785f30c7e129c4cb51658a761b428b1c349132145862ce86171e2d457611082e4a2b33c142e68360a2af0b3c1324f178be63c5a8a0c1bf038a15d44cf50398ba61be280dd0af05e240e24d0c7af0fe121561788990881310244ce44c18cd613043538851889e10423d1c619075642f22b0c6910b5e1ab220dc41d1fe6210c3db849c8813269c4d089a52036195c204899f0836268c25488090c3219fc4c7867d133217dc421883f0fb239c431f853722b218441678972883710244cf867f131e26844d286dd0c061b348ae8397228225ca204c9a1134a18248b0898f0d0226647b59161131e1a044cc89a1134a18242b0901b0cba195c42a885310a2215c8ab86dd108620fc4d187ad0f6e1f6473886190be212a431c863f0b36085416782d30aea3a144b983f10812074429b86d106f60e544c983ab20d20d840b080950ba208e423e80a90e0212fc29287a308d200cc4cb80ef093a1b9421c841b0b4d45864d089a50c12406c8ae884322821f644b9839703b23a842ba86dd0b36268c8afc6190be212a431c515d9342269432b91570d9a0e4c4c983ab0dad450641f8e7110861f644d089a5203617fc8a086dd13460b3c30c84a90c7d450632e86cd06f60e4c4c983ab1e4b08cc1b049a1a03619dc33d852d133e263c4d0883f0dd229e44d186010b6a15d40ec87ff12e5268633b899f0cae3d4c40489a1134616bc3008f250fed406e4ca9141107e45744d286790cee26644cf901b1ea626828aed141107e195c8ab8f4f1329455e36e8809134545064ca8e710dd245744cc9157134a3bcc8af898f0cfe267c8a0869f1edd457e307853b22b1457673889950cf21a044d2898f0c1e14e48acc6d122b20e4c1cb8993046625ca8adc59b058a18ea8acc65d0da20dec1c9899307560d828abc67714f2267c4d1840d881a15ca8aac5370da1454e29b8998849f19cc891824f06ed39e63098e78a2a3118c8a7c46708214536336832aa297166c78282cf228b4514421514985f63a2489fc32b02ae048a89bc1d90c1a0a1253ec7db101d29e653c8f930bde14b435f867b227e29f44c74a798bde44cc4cc913714f226544c99141070220ba89bd13721ea263a8a2c7d90c7544de89b8a7914fa20bc4ca91419f56267a89dc689132129f61bd82fb071a25cc1218f3294f317bc8998999227629e41d5899294f719ec1c286ba94f344ec28185ef21ea29ec53c89950a5a451435f4a798c3229f453c8687228239f43694a7ba27643d42f7898f228a1aec41786570bde))) (q (q (ReplayFast.packedGroup 6 0xf401d8c3aa423110c21f8cc49f1f06bc7c7453b81fa434429d8122a41f30ac5bd8bbf184a3054613803701b602bc026820b028a3e82904d2090de1483606b80df1719482e37a86f10e02436638990d8a4131c4c08c520782b606ac07680e90511481627484870829480e01c803d1799480607382b305d547fe00f806d01713fbe01c8feea3fb0c9c8da51fb99ca151467751f9809a01245d051f7812e032a8faced103f9419e31b9066a3e747cc638820718b947ce10a820b189147c663883cf195547be22491aea3db0f3c5e251eb97a615145e84fa381e63e8a8f4cce10c6e31ba8f3c1551f91479633486a8a3c7033c7a2518f829a463a8f0c1690351477e2ac855b137626e44db89bf07a20f1c30b8f27228b17b48a251dd88e2133c58651b58ab2157c8da51db990231f42398b82a3b3009c05c51d797fe2fe41868bbca3ab159461051d3827604c28e8c0cb239f0ef40d051cd809e012c5f651c987a22f128cdc0b901323d4287dc55b0abe07f27e6c3d118d52bfe6a48aff185135266a485450a8633b26a4cce10a82336a681c5590abe08940ef488989520fdc66244ab999a135467943119842135461340f98ab215742098ef31a05005e18886c701f20e541cb86690ab2157c30882511f9a12ac040807f00ea03348cd91cb03be1a9c8cb91c71a9230b40d28c4719f233342ac855b087e15941088a331462222403490fb0f3e33a400b91c8a38f15642ae84e3082512ae3088397072a03e418886c71f9a12ac8e391cb08a2468a8e5c5590ab63fe475891aca38f12ac33485590abe1a9c8cb8c2d034e06948e3808708623ffc22681df1a92156467c8cd7199a33a4623804f07be08442b286f114661d1c8e4c4a907f5471e8e391af19ad471e33486a91dd6156c10e822719f2317c6748c75238b15fc31b8a38a37f1e4c37951af8ab615742145067852e0b52255c4ab235d3f36833859b237e0b6c7e691c513220e9c8e151c58752470e1de8cc0a3830d1c1e94fcd8ab6264c4d589e3138220f634683ad107a07b47e651bf8bba1942833c6690bba1aa48338eeaa37b216442e8088a377214c42b8088a34733cc67485451859419e170822b0c990c4630886cb0dba0c4278fc33917b93a7e2f1866f157f149448cc041234512ae03a807703550c4630886cb01f20e541cb85e30bca0c440228043007e01d403b8287092606ac16280450cde0104278807b0ab6156403c85bf007e010c1bd84ab123230846098b7b08ee249c2b28c2a9233150c44f8865112a216443fc3ab237912ae48c8cf48623184436580f9072e0f8c1888c2910fe246467a869f09552466614859b12a6246435184aa92ab055c7e4494f8ab2156c78f8a14923319a43568ebb190e41ec13a8bd5061a310a43fcc29034a069c2ad855d10fe1a8c34f85130a2a3aec6438cf5085209ec13a821712a6334c5c88c4306920c340278439006e2f547a281210e4603bc07d812f17e521fe61484ab99da151467043118c220e5c1ca86cb07c6253c55f831110fe12ac61244ad80d21e7c1ff44ab8ab6157412884a9095a12ac29f8c270d461a7c2898c19185610a410b86371846305c027827b16f6254c1a88e9c90ff0f8c2f1866f10fe307c0cb852490ff0eac48c887e862318443658395072e0dec2f1866f0ab6069c2a08543034a0c4451c89e51ea60eac41f8e711a32419a188ce9f0ab218648dd895312aa0eac17986d9237a210441f83d1042a0b343b48e7120d20d8411d8cdb0992156c2ae86a30a2610a463d8c7f033a067c027843917ca2e9406180f70e161c5437a811500760c424aac5590ab625528dec6190db2210c41f87d91ce218fc2e485ed13c20bcc1b051bb8c3233bc3518c89078e0f4436c8f090c813a7e33785590ab61a8434f8c8509d60f4422791ba957f253c55f85410a863a7c672869f19b546ee7588c6c9d3f166c74f4f1f942616745084e9f9ea2156c8d9807300aa015c03788930a2e426255fc6b30a9e15642ad8aff0d461a7c83d8c1918562efc74f8c17078a46dc51c86851e4e210450a8abf0996254c78f89e4a36f18dc6124e9f84ea46c44a94aff984e14fc612495593c616744f049538ab2156c4dd89b90b3a26da4a8d1b11361253e451887fa3663d4224ac5590ab601cc03885be81f30e541cb8a2f092a1b1c36e80f887c725541f140f992a60dec2ac855b12a203e44a782c51452289c4ef8a2b0d0a187c1d585ed228a3c121f1c66923362bfc0d581c1a33e1ab207cc6b30a9e15642ad8a29144e26d443f888313be28ac342861f05e619fc1d585ed1e0a210c420883f108e3ed43ec881f1ce21bb42b4856b0c7218ec1f1906906c20f5421d820d0382038407c823b06a23a7a4a7d1ab0d3e26d44ef89cb07560d244a78c84a35732241e88c70a34f30cc2b28c7c9d7730a464383d118dd2bfe8cd8f3c95fb28a42ce8a2a92a70dec1a386a10d462bf44a8c9530756254257eccef13be0eac4a74955a356056c03a81aa92a715642ad8aff15fa1674580495192a6254451549538bc619bc2ac855b15fa2ad45aa8ebb1e4d25462ad859d145125362ac855b12a225342ce8954929f1acc2a785590ab628a451389b514561a1479382f30cfe17b442188411f6a1da440f8569062a03d47d1494b8ab2156c4a5894f0b3a254a24ad1a7092a46da8dcc1ed18a1) (ReplayFast.packedGroup 6 0x42241e68bfea117300c5c3908981ae430281cc889078e32422bec33d0c22005c1f080271f2214ec2f28703064e15f40e64703850a0a2c07580b8867b184400b83e1004e3e4429d86cd0ce20cf4351832c8a7717942ac855f047a02e403f80eb03be0a1219ec3e101de073430880170d9a1b742f286710ab2156c128903902060cf4145823d060e0cb4350853b0e062bf219ec3e12072040c7c88027039a184400b86cd0dba1b4433485e50ab2156c2ae80b9010201fc0758ecd0b7e0a1419e86aca0730f8430880170da219bc3388fef8a3604327c8c611002e45a275bc4f517e932ee1e68bc69633035c0574703a47218d48f581130e2e1c0c9178b17971a15145c74889879a0f0c63d487f9976151465c457d84ee48aa1f0c611002e1b4429c83e08a77303c29d8bd6867b088c2af855b03fa0cf48da43e18c22005c36885590aba0f8429b841489a7286c5148a01083a15f21f0c1cd0c22005c36686dd0da219a429b888907c221fc58c84d3236a1ab48f78b1718fe32641858bce89a719a4444887f16320c1c2694ea381e6044c3888b138e52059243fc5e5246a19c41428ea3058a21fc89f812690ff19c42ac855b06622c5c589894f15fa3adc7c88a33146e27844f984a906fa21fa7c8c56507ee30dc1be89d69d6f325461d830f17992c5e2ac8b16911319c42ac86a1233e048c1968d0307c626b44dd89b5136222244db43e18cd215642af83e11632134c18391b503be1ab4624c0870106145a58cc12702460c9c0ac86ac89a715642ad855f1632146c4a9894f15fa074c0fe84d3067b09dc19e44d38bca48d42f185590512134c7898897111622244354b6f813e3c4a58ccbd70a76146c607453b8282094407981130e2e1c0c91791f104ee2e4a1f0c5e50ab6157c1288285051647d407590d1082e156429d8307024e0f8c3518b1307c22f345e091eb212d2c4e8448caa8a7703ac8ff8b130a752c5e4a989ad136226dc1fb8cca8a7719c4195853a962719c4351822708a63b64198895323f626d257ecafd144d18d66058545181115f65178a2714522bf4405454fa3fe468211ec5e5047914ee4a991df1911134e05280e701920baa25dcc810a8a32121f1d21f186631e41878bc687c3487c0d18f91061e2fe461980f30d46422a1afc0d117610cf63388307065a0d1c35086a3246e47cc91c921123da0cf46338c0518a60374079804d1fdd0cf691c920323da0cf46058bfb17fa135402680dd24110cf607983cf189231b40268fa3034e3fba0e6c611002e1b3436e85e50ce2073419e920724460cb219ec5e5246a0f8a11ec28b21660a220e6c611002e1b3436e85e5246a1b4433885590aba094460e8b13050a0a2c60980eb162e30ac0e68c21240a2efc198830f12a507365898c1304a2005c30886cd0bca48d436e8285051603ac58b8c2b04222dbc60e86d10ce2153c2ad855f0aca10fc58c82270d460bac613828f1d6e0c1c1988357039a14ec0fe873b0e8a2fdc60a87070df61f543cf81af03e216ac88e81ef0c2e15f46118057184a18d484a8f13017203ec2358bdd07f60ffc19e801309760f84269903906be08f284ac28f0116025c5ce80d501853ade60e8953061e2efc0ab92311fbd2c666158c130aca3074338855918320cac18489b6962f304c01d8c1d0ab2156c2af86a11d621a7c8cf82291d6e30642188c2705d6308c184820f184a052c02783bf183e200c1598c15173a42548474b13802e307430886cd162609dc60b8b1718561a8486d4b17962e30845898277182e005c60e86110d9a1b7458c90db8796306258cd1b50d460c9c6138b15177d2c5e5898277182e184400b86cd0dba1b442ac855b0aba3b342278447185630946118ea90c6e30542bf8a389627005c30886cd0dba1b442f285590ab615741288289216608849248b13064e1a843518bbf1856309c7548445182a2c546108ecd088e30949078c230afe28a42548a38962b19bc1f884d509de253a589c6110bca005c14482c516f6307436686dd246a1b4433485e30ce215642ad8251065a30649128c270d5a166c75884950896113c2188c231842309424783df08e6036c5898bdd029a03ec2648f1307f2022c3cc90da962713d458a8b1916262c5c30b91451ea5489636e85590aba1a7c91384e5185630840a6843f042e2f7402592250e02490c6125225806e1bd49229224a49319c4924832d183204f40a58bdd184e492e272814ca4930c9c3519247977e05146135245819a033c17582b31739490e23980db015d2aae2bf8aaaa4830c2c0a18112a47f04e491ec0f1025d48562b28c36a4234844665843b19c93f0e90a8fc3188948ee187908e9f23480c6558c37179632546278c9d242a48440a08565009a06bc06f8f90a47305240a08bd2a46f480c2ad855f1956319463c8c031796325410a80dd044646d40a080f3087e0c1c08987171e8a01340fe8c4ea46b010c01f828aa4670f345c152319f92009c8b280b8a45f035c916c08f015148ae9158c79079e3182915c3cd07a23192859c5590abe42ca881c085220548a607080d31761489e2268ecd9d9a1042912c3bf183d05360a680fb0245488e90e81551dc60a22910c1890585487e90f8bcb06122f0290fc30b061a30da90ec155243703a40d55219983230741e58c16a42f32742a28ca2a42b08441058c2ea427)) (q (ReplayFast.packedGroup 6 0x1f6431f409b813602e26e9d0af13a9362e6fe8dd3079e362a988c70301320a2a53eca7d0c754c3e07580bea61b17542ef848aa61711342094e839d060dda984c61d0c754c1e3488592a5cf0eec9735305937e0e244c6530380d21e9c25753018b5e40242ba8577088e0f9c305840e8217110c085412582b2049297fced505760b0c11092f4a5fb08a41764d8f9b1e0f141e38d849b1f375c1e48d8ea5f719cc1b68524a5f317cc13352f7891a12440228464a1af00bc86b52f581ce0bb2979c24907760de2978c09901794bbe402880ca5db0dfc4bf514985f6452407e8e8921620cb28a4c2fb22920774041822302460cb2975c23705ea07b43b8c341053e1d8c3b84f5f8c56193c7af8fbaa03f090480f52e98c5e0aec8ad8592a5cf092476d52e58d1239847498f050b9a3d62971c4630c0a3d5a970c5f50cee15aa160c61d05813b262318ec8a5bf181c1218284a5bb18641c482cf212d4b6e1c482c9045e3f8296cc381046e20bc7ad8f58a5af0e0435d882d1d260eac3448f590b9a4032965c82d0b9a4b2a7ebcfd70fed4b3e11f86070bd13d361668f4ca5673f843ad8838a01b4034782505d94f63d6c82e4f2585e60e0c7924b158a062c52083c5bb020d40a62f79028a4a317bc967522782764942838c433244d1c9609e872489bf082c8384005809e00121f0c14107c1130626f84c0a257156c895442b80ae10aa3c2c6890f094a9622292b2a3e317bc95242c18bde0b02860c37f21813e6607b8f98962703dc5895167812247c2889c13b2225106e312841aa17314648b345cb8b9642e2732c5d71cc94b4e17a92d2a2a718648a952ad888a4ab2844c143211149f606a927c84d7036413551f581aa47d28d0c43f2341422e09f908aa28b03548a2523b840a48ea2a7c03f0a9d40e61a39038a5ab050408a50cb819e432a88ec20b223944b6107912ca19b113c86643e58aaa0f92960c0eb25814ad611292b4a5430e4c950524d81c64932912c2232449483e227920ea4df087c937508f840a423a11ec5d704791d960ab876490531884414508d84424232850c0d52141346e0708d1a8f731a143dc48138272204a401c21b100504a60aa81288fd701043f549938caa264a89fc097227d47de0aa90d48b1f01242c7518d888e46328e3c0e323ed459622691c69deb183c8b24ed580863b523c2c3b50f0a3bd2969c233076a0d82968c38b059a3f4c87a5029a052454a954c2ff25514b3e8069152a53f3d9c94f4edf828a3b7a966c2db20b54b2e7498360a5930e5c36652c78dba418a962c53921294b0e2e085c9216d3dee1138f7aa583088413b82eca57f08840ed52bda2460ddc12481f8a23f055c86f43ff887e159405c8eab08d609441ff911f256d4aee025813f0de94ae674281dca56f082c2b280a3835e0722050c0e701960284051510b80ce017c057910b07f54ad62b881dea567085c0a586f4a563181c32752af82463f24013801b03a63aaa956c14b0a214aae01e87990dea00341fc400381d64a52000c00100060592058c0b100654aa617e8032a1bb06cc86e52a788ae11e2952c2cf202e3c2c31f42c1859a18ea15cc2c10bc20ae2150c61d05414a8e30486d0a5433a0c76d529f908e1b6294ec83f1ce240f2946d28d09154a6e41a8fb50ad94a662ae8559082504060aa812321aa0404292529781d24a5604c8eaaa52717bc53d5291941e14bc4f8528f846e208a946c6131d561232945c17f0a494a267308ff2855703c415550e582724392943cf9724b11c961a98725025d042e8df85a68213042c084528588ea4a0e04692829cef182c73b519981064662941c0cf01554a061ef923ca3c3035c04791e1015549fe2248088a4fb02448fa4b13811e00dc06f813b00962c4c373527b8d3a3b7293ccf450fa6143a2c8c6910b210a367a2873703510a0e14185db051949de34d8674a4eb057486d52738af607f2938c0271d5549be2c581fca317462c0d4526d889e104a935c44b085149a60ed9267a322077a932c0e924c7121c05c526181d23aaa92fc3e7088e103a92ec44d0a2d496e06d84730155496604780aaa47b10d420f4f9982763e6409847258ef61c92155c139055648f292bc21d06b1495604680cf0189494e2248426a4a303c41f0524f812e038c05c524d877647da924c0fb2325491607d8134a46f03f474c50f7809e43da00dc01b00420222918c1b706090c6618c8674a1b33e5c86c5227809e0f7c80052258632077a911c14121a502761928ec08137026c04e85e8a43f1bd40048114a41f15c420850e7889e439a903c29d018547d624d80c4a3e30a5c0615111807244428f6c039028a110488851df93c226dc1c28a34a3430f7c2bf8420a28b023423980aca27f038c75550db807e03a404450c586fa0ea440a50c1875608cc7ae50978d120ebc1a48f7d1e0942561cb90f087d30fa420a508b89ea04c2844c0f3061a044a135c25b0159098e13185c904d541c602684390afe1bcc3a781f29f4b00ec09f804b088a41aa7c8c13b01ee3e640974ee981e605142688edf822a3e942854e9982b243122bec0811d3114ee10281af03950aae8388114800b1e947a28005083d028605082ab01950f860d48edf02290cf62238ee8839b024406140178c2209442f28017039a0f8401380ef1f2214ec19e80fd0e060c9c2be908b2466) (ReplayFast.packedGroup 6 0x2c0e35451809a3e3a4d0c5f70f6a14a44d052cd8c0e4b32a27cde90aca36d2a26c38107564032a25c0e101b6099aa24c82d1cc2510aa23c52913f145d68ba8842a88b0ec436c5443875e1f92a1fc627287d510677e86d8a7e317d489949a193424fc2a1fc3b70db13d261d88f488cc31b6436b85cd0cc142ee359862508ae42ea787c5ed0a5e0fdc7878f88a87b058473f543b8c321b62a1cc59d10513c3e7879334a7d316749f454378a0a37daa1ac4a726c550ce3449376a86318b475e542f82e64c52a16c5ef226550ae247853ca8530eac1c08f051dfa42aa531c6050c0e298a971d2e30a79509e41a87d905811f1625084570f8946fe8df85a8a84b11242144f41859a3d0289ac619226a2022a11c3f109d5508630085b50c95507e07682eca83b19dc80b541b9e1250661678f409f7312847dc54178d0e2022a0ac2f10d022072a09c23f226d3e3e1028f8ea2131c843a59108a8230234061540f84f6000aa06c44d008a01440738f7aa8170e54878540982aa3b0a702c3c91c09501e38b8116a80b03ac1765403a4162b1aa00c1ed147942062319080a7ff009c03e812089970064397816281eb03d426583e09f5f4b847d79026a74b18b411f82db274948be29b90949f433e8491753b98c5a08fc16d93b905114ff60c382bca7f71f643c153f986fe26329d2d3a505794d0e078911088c34d0c7e5440188c210029cbc671272d4d4621f9350a63b0e0498e516781a6459a9bdc68726f5415633e90549f1319e47c447b58cfa1ed282fc5f920bd48960db9224a7ef013489253f5828244429f9c60926c14fc61fb93ef89424a9a9f6c7d927d7186c2538638a7d3185c31c53e787e2166c7fe53e58c0e0b6c32850c781e2431a9f1c23706c13d062f88f40a7c30e0452153df85b60af235ccfaf0d714f7616d92b0a7b70af41de53d986fa0c4a9ebc37d13790f9e1f38410a443062c91051a98c0e18b48d453d5894e18fa9e9c4a90be218fa9e8c6190c713afe2ad862f1d7d4d2e2538b26a277128489d4345809a012c1a2515b8c724d2c23e5137a092456c89b53cd89d613b420593cca56b06cc95a47fd8e7a1ff29e7c6b50c4e08dc2e953cd823e02229e5c3f109e14b2630892c8a793111437a53c7847e18b416d82baa78b08b43c253c3833e0af29e0d2d31ece211c7b653bf894e151a9ddc23327752a563138a94a6ef0bd41da9376a77b08fc15e53bb8c321e129dcd24f05794ede13682790bd12a563128a94a51f189c94753b584860b929d9d2c320194ec61f892a6a75f176429252518c324942840c60521014eb62f786b8880310042454b2f8c32189459753ab80a601440d053a9951a1b4a9d3c2330f09404622b8639202212729d2d24f050d4e8e0a88134a7431864814539f847e44da7f0c33b103d1d5e3ab8fe0a73b118c29c8524a16f0edc3138237216d4e6e165863a94c317cc2f88a60900b18a422b8804a2b33984749915890770e1c11985fd1075137e17b84dea73317b42e953978ab23b541954f898a5e3e229cad39313bd1dfe1d5877ea7270e0451653918bce119c234923500654e3e8608752a71b27c41fb8a26a6af39c49ab8806a08f08bc1649046a717189c9b753898e1a030a9c3c04300820cc29c2c5fd25ad4e0e1de8e14a6ff0ebc4e54a83875e0ec454150a7876241ba54dd37f130529b617c82f70dc21cec0e34a47948e29b41648a9a82ef05dc853538181d2441a9b5d36b14594dfe1c68a2ca6fb05cc979537b8c4a3c129bcce730ed5172e35985caa6ef4b0c96b53698d6a39c49b453379ea24cdc2924a8d8c4e2a329bac62d1d7d199e1c488308b9f1e042e745cb8b96199c40f8f670b9f21048ac45cb8b9e172a9b9d02b13052a363128a8c9e7718b479d53719c4e386426a8d4ea6df17f41c6900ca59f18b4967417787020dfc537417582ee05d4789536d86fa26d29b5c38b13694d769ae8378a6d34d5c40e5337898a131c99b85e89bdf150c6f74a47859e0b3452353138fc6129c30d9312a0e703c409c9072a6cf0dfc4c150578c22005c82b5309859a4c229b2c7d90fc54d8e166861d0c7d4d8602280430af14d7e29789fa9f77078c7dd4e818c02193c74085748edb1db441c5035875a40d2905c38b137d206e06d920a8b8b0e0435883a705ea1a3c2e2881b0d754d7612183a2a6b74aa433a535987ae051c8f053578b9e19941b053558dc21bf29a9c2c5050d0dd61bc837505f60e8a9a8c56507f54d3e221828ca69b0fdc953534b8b360fc4742534984920eec1ba534785f64bca151c04d00920a8a9a2c66d0d594d0e7ad9016a677427c0a3933a8b33015402b8598a683179c143474d83de1d34391533f81ba0b527cdc0c51f3606a299ec0f3022541ce839812ea31703cc0a0918aa677110c81f53298aa64ca299ccedd024d15b62b690aea66f092c1238032a66b128c9534e9b8d6a0bd47e5868f1d354cce2348467255200cc0e7832aa07b0ea411b83648ed70e9c81e456d8ed615b2998c5530c42174a997cf9907a94cae30d932aa65b009c091532b894618e2994c68b103d4c9e37a9118a64b17642f3828aa647010c01f8282a6431e2c1e9531f88da18fa98ec37f13153af63028ebca637020c03e82e4817703ac05d5319844e0b9298bc15721a94c5612182fb07220dda812c39120493d0630d8f40a627)))) (q (q (q (ReplayFast.packedGroup 6 0x55ca3c835919560c9ca2b88a3051624641bb42df9ff2041c2ee85e30bca19c42eb82df0082055ca3c8cab28ae0dc41bb88a31ead0b7e083855f0ab20774622855b03fa31746778ccb12ce19bc5eb84ef09aa2d0c49e893b14d616ec0e28a9915660d5c04482df296d3fe60838cf9121b1b744b348d7921a25b40f688d692cf157c2ac89670446077400b8e55820e330636f8cf918db52845204b6789aa28625afcc0f1f462f5a4b3ca412942259a188c311177d259e4b3810719962d7c622866f0ab228645b386df002e1b1ca5284f1064a26fa5b3c967020e332c5af8a190dbe175c8aa4b5f820e31142f286710ab2157c2648b5f19561b7c00b94a527f226fc4f4914906ed2d7e2648abd17ae13543518cee957b0c944aa4a4b99f233342b28c4692cf259c2ad855f044e07f4083855919f233346238c5f0aca3f945b2857f23de335a4b8d1d51855259e083855919f233346238c750aca2d9c31b8ce892bb0dec5258a7692b7328c64a84d517952566a4e8c6c91ab314c2398b7e8fcf17943388f33077916ee5a381ed15a5041e350855b0abe08ac0fe859b0bba17942ac85d7020e23544ac895d16b62b6c2dd87e7123e51dc1ab8d03157a1fbc538801705b60a1414382bd249a0e7248fc5dd0bae0b7c32847e791aa524c1158b610d421f9c53882ed22dd1f9e115919f06b20c1c46a855b16be2d8430b85591ff210c44ae94931e8e16ec5ad895b12ae041c35086a50abe07f42cd85dd0bca094400b8b6319e6317c674891f058a038415e8187185a05241e78f8f195e1f9c623491f8cee17b4786863b28464d7a2ddc8d515b6041c350855b0abe08ac0fe85dd0bca0aec16180e7123e02142dd835905da40946608b04923f177408385e50ab6157c11581fd05760b0c07388d515b615645ad895d12b2166c7fc8089278e0d5c53887ef1579235608386a10d4a156c2af822b03fa17742f29221234505be2f286710abe157446a8a8911ae0e9c545816f06f1041e0838a2f0d421a940c591a2820f156c2af822b03fa041c5af8a9d15b60eb48dc4107a9ba1a8435294e123461a842ee85590bae156ca6f8ff90ca215642ad8ff906ae1a842eb8e5501da005c4b39025020e24344b892d9123d538635086a511aa235c8d18fa929bf02048834cc1874e33027d4c6a1045619a42ac855b1ff23ea4a6454dd8d421a942ad822b0b360d640ad91a3157a2d7c54e883d15b5536e51b8a1907ee27eaa6cc5590abe521aa6bcc3f16fa11cc61d54d5971211d466254d38bc615642eb855d1d9a124420854d18dd220baa67c5e50ce2533648c837728ad532e6458410a99317742eb864f0d421942a63cb87192a11cc64e44ab89562f62a62cb7b182e096c60954c383ba0c8c1444bff97fa2ffc1e88bf6a983087c0fd54bf982630641848c1ca94701e403a82e494ef156453b8ac716160dfca518c36a97b3184619825b170552ee1078213186152e61f884ee97532e745d283cd175152de2ee85d70c9d52d6625857f18fd52ce6698543199d3e0e2ac855f008608847c181dca96330bc2b28c52a6bf178c2eb852709164d7a4b3c2e105c6259aa57c5fb295b14b435f54ab89ce52329afd35f143152a62ac8a369fa73f4c41751d5a3aa304aa53d217183952964c681c5146d528e5b481c514ed52862ac855b147a167451b46b98d7215a259ac6170c362cd2a11c80f0dd220443eb866f0cee409c2b485272845527e0718088a93b2f1426a8c66a937311c63a825b172952666748c2d0a8633daa4bc21f1da55256334866f0ce2060c0be8feca92715642ad9491810201fc2df4b258bc6175c2ad949109162c92a48c5ed29222d7c53a84a9059e190aa48c5ed0c2e458431c84a914e12c96592916114cd523e33b861722e152362269298a35746ac615548b8c6e31d2a44c0fb1fd14866915921884eb15642af8275290f08840ee51e9a3d233d28dbcc2b236e305aa42cc430aca33227d0cc211712301406b81411f41520e00792d4a9031aac2288eb096df040c5b74eaf8bba17947578ed2a8ff11442df535d8a6a118c302848a8c9b176c2f0864c9cab03b498c4daf9b5e39542a28e5286e74d741b9547d871e46f2a3dc60d0b5e15d2728c5430a823942a3cc32506b11fd641087f5105151de2dd85bd011151d622b841aa7db17d47a9859d27da210aa39c5b30b213d861178f60a8e31a241d78fc69e5f24dc33c892b1e5e25a2a37cf9f01893e6e0468f9aa4ff0f3c1e48e1483e70ce40f94efb80ae49fa77bcefb1ded3c961d58f24a8db1f44288546b876e51a6313877c9cf70eac73d54679e4e3c543dc54658cae3c122c2c68b0b094d6e2f1846926b54e664218ff29e4312e434385ca9cf73c94739937a9b9f0f2c14f46658aa24e62331c3a91bc5197e2a885f51e4220ba1b3cdcf06cd120633186590cbe199473d447b8902171c23d54639072211c73454618cee4b5a85ac3ab0efb1df4a30865d2169518678286570ef94b4e1c392d2a2a70ed48a9545f8bde1aeaa2ec3ab0cc1516e86e81f9043a0caa180c22503b90936180824d06f116163108584a8b31a148be52d18d0e45f2829c3ad25a13ece1c8931505f6414c7d98e79262d4ece04c8032a10717d484152cb87564b0c9d992cb0d75515e9f089e8a8ab010c020832ea8a70cac88f83309d5b090c1c88eac8017) (ReplayFast.packedGroup 6 0x87c768832b186e32ac5298ac1158e2a9c2b18460928f03e41a48c78826f014c02a81368ebf1d7c4a380172609251e9058a4291af2f845fa857f17d91d7e4518671121a07a42f2875f06ee235c35b945691af19c42f281e9121a1d7c1bb855b01f20cac75485dd128e2a2c585801729b2486415e818705751d7e3af88d7128f4fe400b93e091af03e4338945511ae05d454548d781f219c4a2a832d01fa3c4c04f855b06563aa42ee85e5057a536400b8a428fcf3c7c60a475f81f219c4a2a832d01fa3c4c04f89190ab60cac75481bf0bba17942ac838d134e28dc4c682bd0bea4b341628a4118da185c53e92e083d3156c2af828f040207a41de940118a107a62ad940103d115b61a481c5186507a62ad855f051e080407c8c4b069219c42f281e906ee0dec2ac8a3d146e26fc3118391072626345218fb729a21d7a0f4c55b0abe0a3c10080f903d2312c628836b02fa313c1e68c1483d3156ca00413797d20ce46274107810a021c1ac40f9826e041c22380f8820f07a400b813711aa041c33485590ab615b407c8081010e113435386dd05da28f437b90990a8a2d6c5388b610b3a0b3c63840f983d2005c09b80f90fce1fbe36e89d50ab231b44c689bf0fde28da3f3c1372532251c0f4456d83d204dc46a81070cde15642ae87e701f24a642088ecd1dea15b42dd88d712af056c1ac807f220d15b609b92990ab215742088ef506f6005c1f8855b15c22d9453a85f912ae2b0c33f81c50ad9255e09b9299128f15642ae84111dea3b3407c866f11af0c9435184ec8fcf07a400b813711aa041c334855b0102021c22686a70dba0bb488385bb236e2daa37bc93d199d16ee46b8c2283d3041c2ee85d703d216ec72a41e9820e3f9409b855b0b1207a22b3c567088a110c66d4567a13633ba0f4c90d0dbe159c46a810721321f9c49e8437009e18c446a810703d23f0c09b85dd0ab2175c2ae864f128e1bdc20a846b12ae440c46b49578292151406f89571f091bde21b804f11aa041c264910311ae05242a280df0a22255c37b4947808a15642ae929908222004264846b1056235a49ecce50afe315a499c15b1dc5235e60a857f18551f9e36f863111aa041c0f48fc3026e15642ae8cd518aa30f4222804d00761f9c94c8415010211ac66788d7090e2e2c06d91071f16308a46bc81b19a51f9e0f48c3d0076041c66a84450ace23547e181370992235462a804d0fce02046679107184605242a280df1f191f9e2f1866f0ab2175c2ae84110a6a3c7427689190921159e09b88d50bba17942ac855b0aba01cc028805712da4a6420889471266107462a88d71e3a065c161442b8ace33e20f4c6690ce204dc3f3844d0ab610ac0f488d5020e33e462f8cd70afe28f23f3c93d03d3088c351855f0ab2077400b91b5064647f40df813707e2235408385dd0bae156c36f94a903d216ac5b68ae50c9e0b6c55081ed075a1f9c62845ab8bea19dc94d902683d3005c337852709da206a09bc5ab026e0c8c8da4137a95216ac0f481371277055ca3c490d8ab628f246ac55b0abe462209bca6b121a19bc53586a309de04dc40d94850a7a041c4b388d50b5617742f186710bae193c247827b281e0e7c979931891ab17742f185d722f6193a40dca19148614ac51747fd8852330a2d5c1070cd224ec353813712ce18c42f286710ab2175c36e881b02ae47f43fe83590406089c10e8ec1050a0ddc4ae8a77192a30dc2d5867b0aca2b7c5398461160d1ff640d91fd12ce1b7409b8631020e156c2af830706aa07f47e185ab295252c452185e50bae0e344c6828b22de533a2d5cc95186e313c21f85650a761ff42d5481b92ce1b7449d81370cde19c42ac84ef10360cc446a895b15662a6461d8bcd061e500a54cc56515312ace5b4838b15812a6662084d5178123562ac8b4d16862acc1c592151929206e337893b09de259c09b81070bc615642eb855b0abe3aa48da8223060e077457c908d05b64844247881b168e2b4c54c8b1103da235462b481b8bc6175c2478c4510363fe45e6481b84a2480c7fc8c53198e3314026820b028a206a7fcc66f09de1564a6d4c4597122e3c26a8b7495f3259c08394b694d724ec49ec1071fc924ee4b381070bba175c2ddc6a30c95159e62f857f19ad04de0838cf90d46041c665803d12ce19bc33885590ab6157c677843d03d207f47fc813718ba01cc03d8081010a0d6449d947906462f5c2778c45028a13545a18ad30b762d342b38a99127a29ac2308af916cf05d4979493d86463114183804d04a20b6c7c7910718e20374615493b83d204dc042835900e63fe40838cef199624ec49e9149064e2d9a8a4c1071956179433885d71d66533c145493b820e32ac0f48137010a01cc7fc85e50ce215642af81dd188a3acc4c6825f299a2e4a16fc6c7074507a62ee85d7020e259c113864e826f041c6658cef087a00f44b386310ab6157c0fe8c5d009a3fe416f8251127a45bc8a4837b026e0d64a3c830706462f5c622814509aa3e3c49d80cd011104de026843d007a041c1a385590ab604dc0ad815702a230ac5eb8bf509aa2d0c5a38ad3169a16ec0f4833f267e3f4a8a4c55b0abe07f40838c5d22de45240ab8b6796ce2f5a8b7c5dd0bca156c02893df11ad45262eb85e5246a177404482e3256124f67fc81070cde179433885d709de)) (q (ReplayFast.packedGroup 6 0x18f40f68c3b065e0c344dc418f831e051c0a58c2122c6331a0c7c309031e23d4104804d0ab2157c43f94d9211a09445c480370de21b9c7cb86fb03de0044054487f809a30ec90981af1fe9063e47a887f0082082402685e30bca15642af8339066a2fac659805301f63c4c45f8199031e02946108bad180a42340a388bd039a484c81f48f58ab2156c2188ccd0ada484245ec0d103322eb243fc3470c7a2f3461d830d035e050c9018209009a19a41848ccd0fde1b9c7c786fb04a207c424b8ccb0afe330c8d784490d591fbe2ac855b08621fbc2b68cca8fdf10c421c8775a35e330a31ec67104ea0cb4859430984121fbc61d81af0eea319c31e830918421bec15d88bd03dd1dd60708cc486131cec3ba87ef18760174104863d184221fc5d680cf17120c248c28027117e0d4c183830d23062f3245fc339117b0cd45f5818319650c26128827b211e0c2464a487f8c7a308439d87ef187606bc2f2867100a221fc1288017211e44b41838309179a32543328889873a061c1bc487f80a218f461087750fde30ec02e82090bca19c40c38cb3066a0efc1a98c95060e0c345e6866506f20e623f7c7ef18ce034c06c83cb175a2e2464a8281227d1fbe2ac855f211a2e2406d8cc48ebf025c8c2463d879a034406b8c95175a2e242dec097016d15b611486490b7d0b660a0811285af536412880a88577082419c81ee82df0ebc5404137911240e463c40f98bba179402880550585032609b89d502de0aec06480f9074e2a9c585838b06920e7463c416f85ae04dc1d2816f057603244ea80f90bca19c42ac85d70ab60dc41cd895d00f60114021803f11ea0e8c1a48f23050e469c7588c8885af27541d681368577275409b83ad057604dc1d2816e8577032409b83a50bba17942ac855b0abe15b475482bb0586536416d82d705b2423402890251982467c7a385e30bae123c4ea813701f20e9c2de8aef077e476a2b6c9d5026e0e942b69025074e27a22dec559160e032458586770bea156c4f182c505b62c242ce86170c763c2ca2f456d81f219c4197832b019204dc1d285dd0bca15b402a88f7057e19941bc839e8adb03e4338832f0656032409b83a50bba179415d82c300a218f2064c0c913aa04dc2b68335078a317c47b8c748adb032407c8c8c8193005c4ea8137074a03e433885590ab61fbc43f856d28aa0e4c4f18b0714ba0eb454585bd0ebe09d4064475f8ab61d7c47b8497191252d42c491a68ebf17742f28a49057d16f63f7801710fe15b41c9813713aa0eb454583a50bba17941e283c7066e1b7448f82bf17c6060460b456d802e15b44ea8137075a16f22b6c7ef01f219c42b6875f07362a9a2b6c55f002e15640f087ef121a17943388137074a0de44ea80f912ba15b445f88bd02e925762ac8965073524364ea80f90ab22c1c2b68a5c90ff275409b83a501f2179433885590abe0dc45838a5d075a2a2c43f81e10ada2a9a43fc5dd0bca19c49cb832b29b20aea3f7c137074e275231ec6651f820e7a2c0d1c9178d125e32487ee85bb185c7864137826e27520f4c87f183d04de2c08137092e07a431e82dd121a25720f4c2dd0c7a125c0f489a712ba175c035839a92bb03e433485590ab6520435448f78ab6157c10d81fc8737257402a8a5285bb07a424b863d0736269c07c86710ab6157c36f82dd03fa29cc53a834911ee25b253ac1e90736269c07c83bb18f529ce07c867128aa294a535c7e71831294e2ee85e507763dfc4ae439b826e18f413a849703d203e433486710ab21b7c32486ad07360cbca55890d026e18f413a81e90ab22a7c1de8cbf18721594659490d85b60e7a1cdc2c506f60e6c16d8a9f154229fc1a48fd28c7b17742f28581121a18f49e180f90ab6157c0fe856300fe020c0d591aa949344fca5e496d8ebe2572486c4970b3617742eb890d12cf193c36f495d8ce22d9a4add4ab0d591d7ea2a88f4819317942ee8fe30cde19c42ad855f0aba3aa419482bd057603240cc819321211996020855f0aba027c07e80328c7b17742f282bb0ac632fa2deca490ab22a7c07c855f03c215b453f458183d2269a24bc1370ebe16f41c980170ab2156c51e898d18da29044f48a370d1a185c1198fcb059e17cc35a87831ec61f6433285810c7a125c505491f8726005c07c86690ce2156413a832f0fde1aa435686c7295626346368a4113d228dc59293fb1f9516f636e81370ebe0e4c00b80f90cd219c42ac85d70abe1b2c3548ffb0d5616f4180832f02b23a6400d891f2385243607c91e48ebf156400b80f90abe07843af8c33121a26fa4a3c1990219243600b855929491fbea4992fc8ebf0d244df45638ab6157c10f81fc826f07a4486875f192204dc2b189470bae1b3400b80f90bba17943388559077a1fbc195939729b24ff490c47ef954e294c5608fcb0dba1e0c56287d922c1158e2eb81e90ebe324409b86cd002e03e44ad87ee826f03e463c8563069203e44ad86710bca0ddc63c81370bba178c2eb88f51ead256e33885e506ee31e409b945502e9158e4a3856317d203e463c81370ab2156c2af818f030606646019219183a2ea4048880301a2313c061870b0e7e256c5608ac7154e42cc33b8c3708c2423a4adc6710ab2157ca2a832b065a4234a444563928e03e463c85e50ce215642eb855b0abe0ce462781fd1d52) (ReplayFast.packedGroup 6 0xc245df80ef02722974226948d0822132423590e522221c5c101859f0f7a30ac25886310b7d29765df85270cde13b461384d113f9294e29380d50bc615642eb855d09222dec208808d08ea02ac2268705184e1e9c29f84ae8a9f149c2a74a49843e0af24a3c5f50cee3ca248fc55b0b11243667c948b19d123d603781aa8037011433785590aba0214041806f00fa057494c8411279a19bc20584ed02aa006c090487fa20e1ab235cc6770bea1ae204cc5590aba0264243903724c5040e029810306111d7e33785590aba113ca65926c8e4b4324054454f8cde178c68c445389ea3e620c6c051209d00262ad855d0a9e146c6028009184206240c2842f175a2fac661809101ee21fa004c009179a06348c38bea831b06346638453235e330c27a8a1b0a8a3312229c431031a331c2a7851b180a156c2ae8cc50a8a1d7c2178452831b153c0048bcd02b2139428b8009179a153c9258beb232e0c1c74c80ef010e1144665818d121a31f20c6c55b0abe085c3928339031921fe0b2872f0e1a49f4662454f8eea30840048bcd0cde178c29280fd1992175c662848b0a86153ca6a89f08ffb0a1c1d147758bc619bc945475f829203dc3af850f1f4e474a3afc55b0aba13d49358cc28ccb03ec789446d8a8627c21b5d32d1d550c2e1ae833f13810b5e2728abc85331b1c36f4291860e463a0c7c0510cc906360fe8c528013002416b8c7d021e084c1078c670c7a30ea004ccc505ae31f40a1800917d603c40c78b890522044c38b818d0e821d7a148c2d718fa15642af8307061a0c2c61d8c95050207820c7c00917d603c40258cc505ae31f40a1810f00722dc42ee85590bae157c06d818d02260c1c186830b187618f47728d0303c2319c6298ccb2422193c1288017067218dc74e8add05aa2b8c23682990522197a0c6c04b198a0b5c63e81430072156c2ae87171e8a10c421a87fc8013331416b8c7d0286043c01c805306d61dd43bc871711ea00245d680490de21cf40c68c3b061a42240898c0501de00540e383091712096c633818f06a50c262af855d007e4eca0c6ccc511ea00e41b582d718fa050c0048bad00921bc47cb87750e2e014c08785dd0bca15642eb855f0aba010c31e8c67031a0c1c08980ef001e03cc0198c0501322e24054825106023b54665864f18a60af431b82971345063616b810f0c7a319c0248c7d028600e42ac855f1dca340c0f08c53199609448334009998a23d43ba871706d6014c16b8c7d028600e42ac855f031a319c0048c3b00862dbc60280f302260c1c1858ee51a06078464a8c531996094414088bd17123e5c18440098eea1c5c0c68c67198a23d41b5805305ae31f40a18039061a42240898c05001200545b786f1007e1cf45c4825b038d063616b8c7d021e18f461d9089031a30123baccc50e821dd43afc0e101aa1d7c6338bad18a6216e10d87ef855e3b4a3bac039198a0dac16b8c7d02863d140268c5305ae31f42ac87751dca30ec186885a8eeb043c338855b1d520cba1b5c431086a1dd2184c08f01b202a216bc3090e7a043c01c866f0ce2157c2ae88d518a601343af82d718ce081c43f8c2102820f24659836b052e2eb40288a490fde00fc04b894700651fbe524887f11aa314c16b8c67040e013448f803917121fbc7d04a4985ae319c46a8c5300720134184873d0ebe081c43f8c2102820f24659836b052e064c5d6490d8d4633321b5ccc5121a247c37a870b0bc6175c16a83cf04a21fbc6668c95171244fc5d681cd180a4bc41b5848b0d8e0e7a486c90d199921fe88382d718ce235462983090e7a1d7c7cb80e901ca2e245d687ef011a02a23f7c5590abe094412d90b118750b5e16b893318410b5e3f78bad10fe2e2404683090e7a2354629875f009a247c6628f970072050416b8c3b2506081437a87350e16031425081a890ff1fbc5d6822706121cf446a8c530ebe013448f80390ab2157c84680eb1876081443f827b281e0b94602828f0122441c610814112cb1bd438580c290ff157c2ac908d1876089c46a8c5306121cf4389810f0ce23254198830f247609448c28099180a03cc08981390fda2faa16cc0f305b11fbe184873d11aa314c3af871300a2259461d87ef1842050443f803f012e3c4c07785bd192a25b6187811290ff00e446a8c5306121cf43af89651876081448f804d0fde30840a08f97171221fc1288fa11632535428d8cc890ff30ec10280e7044e0b94842828f196621fc1d780c892cb014411383091f2e15642af8043236a0774846830704a22e2486c922d027230145b78bea8fdf089c184873d11aa314c3af891f187608143f79085196600e40bd8181180a2fac0798139067e4fda3f7cc53187608140d7815b044e09447c081c68ebf33142ac855f01c2035406d8c67175a2e242de908d0ebe325461d825124750c2646a810f0072314c02687ef17d604e4184891f0de2331406d8b890ce215642af80e101aa037c6338bad1842089c84685bd02b63aca48fc91f198925760679410923f110490886a5198d1fbe3f7819d19651fbe3f78c6707920614610490d8c6e1a8466547ef999a314c02680390d421fbc66586a30416331c0a286f1198a23d606f80d5184206045d648bf81be06a2184c20b0612332a45ec04d04161bc2184c6a11999063e5e688f718a619c42ad8347031e))) (q (q (ReplayFast.packedGroup 6 0x305c0708bbf0072140c220875f14fe3e3a148c5590aba027c227841124da014402285e30bae157ca5584e9184e3094248844101c6025c01980ef01f6046c08e8bdd1e8e340c09f82030456087c1148c131832305460b803b067203849fb426b8bc619bc0c78524813f30ac3f78c13042200ec02880450ab6157c6128443013e52ac613894f182e46dc54980e104d61cfc95d8bdd01f63c4c04b94c523123054148908e84d703840c78bf70e021eec1358a9f185109ae2ac855d09d2481420a8b7b08d6023c1354a9fa956309c29f84b508d611d49278b7a929f027ca5586690d5a027c028855d0abe0114612894f01b62dec04b803301f62f74a558c270ab24814614853f10b6039c2ad82271db2111c61185bb09ea2d3a4a7c7ef1826216c60a80e7013e52ac6138c2b184a110c108803b00a201142af855d129e2dec04b803301de03ec5ee813f27ee0cfc60f82b3238d253e60a804d2956309c6158c250886304c108803b0ab2157454f8f450de61f4c3a7894f18322a8420a84c909d24ab429f8c289543029c60a8c2b0422178c2ac85d7092213a48c6814d0b76433c5ee494f9856110c6098211182a013401d8a9f0de61d3c05381af0bca089c76c8447184616ec88e894f051e24ec8c082e4953f52ac613814b027e30645ee82271db2111c2dd894f081605324a7c5590ab6157420a84e9185211d44fa409f985630942218bbf129e2dec06d8aa1013e050c0a28c19281a309a04fc7ef1826216c60a804d1856084401d80450ab215743788f970e26027c5fb9259153e434a04fc85b182a01442af855d013e2dbc0198bdd01de4fdc19f8193183d2a864a787ef0bba17942eb91b70c9e53141438988953f13244adc46b0829253e5df894f0286051460c86a3184d253e61287ef129e03844ad8c16932f307c609885b182a03bc5df866f0ce22f74086833f281e445c60e871112d9256e42d8c1500a215742af8045012e00cc5df8c130cde19c40cd8bdd021a503c0c98c1d0662307c187833f1351253e9278c2b0fde304c108803b184a110c4a78f450fa601442ae855f008a025c01980ef177e121c4ad948d099244424adcc29177e110c613853f09a214424a7c04f132d1fbe61580510bc6175c3f78c19042e253c4ad8bbf0c7a297401c81430922038c5498c27291a11346128c1701c246dc6158443008a156c28a85890112308c10c804f0b7646fa549c6690a061ab24adc7ef0cd2256a4a7c7ef0cd2459435647ef985630942ac855f044646d48fe81dd060e0c8c5df8a93184e05144a787ef090e493a3f7c03904a2110c2f285d716f60a2406d90d9117a1fbc60a494f984e2efc61585dd0bc619bc2ac85d70abe30a42768a5d09a212444a7908d25612a4e02880450bc615642eb855d089a45940af8411293e124253ec01b14fa30b2548c22b1db12a3e1948d0294ff15642af82510602531253ec189177129260bd84108963522c67c417b8bc6175c8b540f98abe15740288097006619bc338818102f6043200dc009003612c400480f910ff440c94c40f98012178c2ac85d70aba03e40aa84e910fe104490d849090ff03e4a55844f010219a443f40f981820114334866f0ce206140bf8a77149203e40378fec94ef19a4337867100da03a47f640f98bca19c42ad858902fe062c1bc866f0cd20614060804514923fb403980711126219c07c887d2376218c20e83b3196929263378a4914fa13b2524d1650bc6175c2ac855d089a104487c84908963156c2c48c230936309200dc0090962006c4cbc91f1845006e004855b0b12156450185590aba0024524844f082249b44cb8a770a6a006a53bc009089e15642ad85bf10e21574208859b0bc63d1c86d916d29a6149c54f4997818217742f28229043e31a462a82bd052e265a524c5dd0ab2175c2ad8a4902aa247c66a8a05140616745038ee30c9d292653f891f179e33542ac855d14ee2e2c01c8a490886178c06a80490ab2175c2ad846b09224a0c8b28a0514061c04668859f028a1bd2524c55b1003162466744b18012011433485dd0ab2175c2ad84b1184a29246728a8f2956281450188710b3a281c356864f22062002547ca4919ca10e420b85dd018217942ad8aa119722a3c47b86f718ae0b0c14e8a90951f32e467280c10bba17942ac85d70ab6193c63582bf05362a3c548859d15252a865e8855b0abe2a8440186f714092a8601c8ce5009203046359229042a2acc66d81450dea1c0455085590aba1324268841519c211ac243928317192acea4684c9154329cc0c18bee950319a43564a7382724d0a524c5590aba113c208846b0182432c5c68487003621c486d8229043e2924635829718ad29262ac855d089e10442ee85e5171a121c438801b132e292486d44b1896229cc0048c29082e15642ae8a031502166c2278ecd153f1ae45044a818ab628142ac8a030bba175c61585bb0b3a281c47b864e94e700245398a7f8eea29f62ac855d090e29de881841094e712c40bf8a7294eb13a48fb4a738012030443880451fd229cc334866f0ce206147f64a738ab21574a5580fb13fe153c274841513fa2804235850521962e3a2a7cced09ea2fca258c4350012153c52984b094bb19bc2ac855d082a104422684ec94a7149c3ba44b181aa01242ac855b0aba2fdc529810317ba280c50288711232) (ReplayFast.packedGroup 6 0x47ec0a4856719aa013c04f8b93006e0a3204fccd5009e006c00480b119ca037c8fd81490ace15642ae9205090e2f5c20a8039099234dc378809f0e26040c9118c0e86bf03cc888429197a2435460441df8a36006c00480d70ab618d440080f3011e00dc2ac855d009e43dc88887010992256c055411b84563d1a058c0b10036178c2eb84910236077c6768b8f08ea11b20efc01b023600242ac855d0bae02c42f184910822111c2278431010e10542648a5d1a920524148850b0f9e1f4c7cb87510f7a0d7c3de80df08a6077c01b847519a6013c7a282170422321c8fe8c4283bf15642af8b8b009e077c44444538ab2156c4fa89f30b3a12d21afc01b01be00242ac855d0bae178c2488411089e10c420a84c90ab633d45c9873913ea27cc0578533291e12d2148c01b023600242ac855d0bae02c42f184910822111c2278431010e021452e866905221ab42ad855f23fa07f47e1430996fa47f45c14291861215642af8291006e0d7c0efd1fd03be0ca45c183cd170d0c2692291cc8523052406f85e30cde1bc47cb8525031e0a446698b8b250a2eba148c4f503222ddc5f992851731046e00485590aba175c05885e309221044223844f086201cc20a84c914ba006c6a4804519b62e346728ccf029200dc06b804f02360a4469b84f504d62fbc0c88fe88523085c1088c8123fa30fa135c4f503362fba08dc0fd01f6114c60440b1803619bc33885590abe02c406f80dd02fa338466d8c6b012e423405b8c3f193a09ac2768bd10662134418789b08163006c0048d490cde15642ad80b10ace046c52e84ed08d64a648c68073052233bc67a8ce519aa2f5c2688a130612027c20e8103095e303c3dd871524450c262688edf1dd203bc1848c0e85231564004866f023613b48c6929914ba11ac00d80b10bc6153c14885248b532834509841d13f90a46039866f09da35242ac855b02060c248e680ef052233446678bcf09a2284c508859f23d90a4604092952472159c14885590ab62bf2148c5dd0bca15642eb855b0abe18c4327908d281e0b6c0568e57052201a43d387d5096a24f42d4454f8ab20024337811b09da463400d92390162159c6a48ced17aa334c01c804f0ebe3034081854f0ded1d7e2ac80090cde046c276918d19a6338452e846b003648e405885671a921d7c0a7819b17691bde2ac855b143e1bdc50e475f97e6153c7cc46f78b3e49e208dc11b0162006c7a890d50206246426491ff08d6015c02a85590ab6224c445887d21321bdc04f859d1055199602986648237002405880450cde15642ae8085010601bc03e929908224f34276811b1fbe2a02058c01b0012011433485590abe1574227926d0ebe1044058806f023e046c0ab919f00663f3c05981170dba0e8c91540b18012156c2c480b08a2311042578f870a1502c600d892d0ab21574004844f082211ac93684c90162333c288822b045231fc1e88c68816324b42ac855d0012113c208846b24da13243af801b1a9202c43e885111812040c48c8bef09ea24fa3e8c1a300e208ac114891917fd02c6496801b00121d7c6a480b08a2315642ad87d10b7d02c60b0801b0ab21574004844f082211ac93684c9008a156c2af851114a216fc318894f00a603ec0588f4694a308ac1148a4f9f9a3202288c01b0ab21574004926d099214423e8c6311055144621b81490a221f4488c492d80121d7c00d8d490bc619bc4968abe94930f44642492d99b6014402b8bb319a2126c496494f90563024667845388a62fba444c35f17262e3c5c88b7d029215041088d3690ff052409d8bf08fdf013c0268c548e73339423a8b928d73051c642456d99320f3463f435f807600dc5be429184063b4c7e1417d81be0d7a0bdcb97179e2f440a7c49b0e7102b601c803b1781027e6778eb719a9006e04f81890012006c04f80ad02f645941488b97008a19bc2ac855d2206247c94c8411175e1324645817d175615b40a7815b17322e9419b82aa8adb2ec45db85dd0bae156c0d5807f00da03b47578ba30c9e47145d0417b852205ec0d5866f010a057427692988523178c337928b09d221fa0bdc5590aba020452440ad813e00242ac855d089e49b420880ad09d205ec0c1c155035502b6004801b14fa027c056869f089e045c5d186a1174a15642ae926d0b3601142ee866f0bca1d7c27685271d9a05f45d582bf292e2e8414a8335150e1ae4542417d830605f4a4a8a7711e902b653e8009089e15642ae8411013e01142f185d7015a0a448b280f909210a460048a7d013e02b422785590aba1044936866f0a6a13b2056c0e500a2113c08b85590aba104493680450bc6179433885d70abe05540c784e91e8e124489f8225012e005c1428033023a222204fca7d003600245ce809f089e045c35080ac822f15642ad856c815b002453e801b173a0a445df8c190286309401c85590aba027c227841108d649b4264859b0cde156c60b80e104261fbc2df869f0dba309c3af84ed08822dec53f8527129e304c68183070ac6305402686f11f2e1c4c056800f022d253e2f286710ab2175c0df830d065e0a1c52886b9149d1fbe60c8c17042630940708bbf028600e42ae855924da1324227841100a201142f185d70abe087c1128c15182646c402687ef184e45942488097006603bc08b87171e8a46bc76747ef809a)) (q (ReplayFast.packedGroup 6 0x503c004800522ca52ac52e846b291a132400d80ad01be33845e88c0924461c6c3c38530815b027ca078009000a4594a558a5d08d6006c0578bd1177a02b45cb814f0e1e1c1c3d3873103520194257891f09362f3a0a7c009000a52ac2ad927d0b122f3a056c55f0ab242340048005295602bc5e08bd1015a113400d885b281a2f0c5e3804d040a051c8d78bcf086a4c9a057c009000a5234264801b008a02bc02880971e2603bc1f040af813e503c075855f0ab242340048005291a1324226801b008a02bc7bd840b029e077c5ed855f0ab242340048005295603ac022844d1ef6027ca0791d7181219c4197855b02a646bc044822904362fec6038c0f09362aaa0efc0f307c1053e00d814100120014a4684c9089a2e945cd8bb1173e083c8d78baf009e10d41af40af803605040048005291a132402980570612489c004800522ca52ac52e846b00362fb45cc8435029d027e075855f0ab242340048005089a52ac00d80450ce20cc404f80af281a3dec0be805300ae077c184840b17da2e645ef8be909360c3c471440b80360024002948d0992489a184c01b02fa0024002948d0992489c5f741df80ae01540238053003605f40a08009000a52ac338833122ca156ca5981df187e32745f7830f218e23bc20e88e283bf0024002948d0992459400d8543086a310c5f98c5b040a29ca057c01b013e050400480052956157c2ac908d015a5234264916507c6046438b80af0162077c2a18c43190e083c8f78cd3009e0b7e21a8f4483bf006c04f81410abe15648468009000a52ac1f1948d0992046405780b10e2e02b42268c81187e083c67491ef022e23dc3f78ccf19ca05ee21c8f448163069c00d40af80120014a4684c9013e006c0a0855f0ab24234a5583e302321c540578c81079a3272057d1190035027e0048005295603ac226801b008a2f2c04f80531ef632ea04fc01b00120014a558bcb177632ec00d813b00120014a558bd122ca2f542a180eb14ba11ac2268045281a3dec02b8bcf086a05ea002c009016215642ae8005089e104429a926c800b2a04002809f19de082c46a8c58813f001454080af013d02962ac855f23e642347e1409f800a027c10580a51502006c16f8c570a8a077a16fc8d515010a462f285590bae157c61894c32369077e031805f040615642af8bc316fe3f0c8da81dd060e0944148409f814a0014031805f04062a0400d85590abe47ec5eb809f236a0774183825103be2e4c148d0d90e6606a20efca81000a02be04f85590abe423446a91f2814b001454091fd013f23547e14005950200240588567003615642ae800519b6027c274920502ae2e3c86a8c0b162605345f8409f800a006c91c8bd319b6037c229803919de334487b8735035200242ad858915020d1c04f8309000a2e3c00d800919b6037c2b3826b014a11ac0ef9299015e302c589925917e21c0437a814d2471077e00480b100361324274923923d61bc47cb80ab001e4442057c0090162159c002809f171e2a041a3830904d60294235801b0346468c66d80df0ab2157c04280870816435491c91eb0de23e5c38980ab015e003c128811303ba0c1c620825f05be485a052c01b001202c466d80df0ab2157420a84c909d248e48f5911306be2fc40c88634813f006c00480b1000a336c06f8a810ace15642ae9205090e48e48f5841508221324040844704d60d7c8688634800b0024058801b084a006c002854515020024058856708a609ac04f81490ab21574148803900d21efc0ef84150992029428641df801202c400d85450292121c0ef8b8c8523006c002854515020024058856708a609ac0a483470ab215748f584e9240a055c20a829106122e342358099a50e1bc2002ca810012159c229801b0ab21574002846b082a11b404c826b029213241a383091f19026605880090ace2a04229855d0ab200142358415099213a423684d108220204135801b0292026492780b90116142c01c835f0dea301c5cd870b23e9142e0a48bcf177a2e5c93e946d0e151346135801b029202945e880391a6d11b600d817d249e4832002c0090162006c21280b10012159c540809f08a60014135801b02920d1c236850b0612134437880691f2e1e9c92c8511179e301c27493168a23144427491fd02ae4a6414890d50102021c25a849b17f22e6c318863717fa0bb442d82eb04a22fec14785a48a232f445de849b032a2e5a268c26b003605241a3830900d21e9c3df87d509a1142e00485590aba48142438bd1179e126c9278b9688db159c540845304d6006c0a480390dea1cd423644d180360524293855b171a2e2c25a849b0c6218dc5b98b8101ce089c176885b05d6143c128801716fe0a3c20e85a50b4e16ac5ae446d8352006a002c26b003605241a38009008a15642ae800509924a6420a8073090e483418486f100d23e5c3d384af199e2e3492c8c0901564a0c7528bb109ea2dbc5f74309807200ec01b830916e909ae46a87ee800b006c0a4800508da0294257946d0f75029600d8149001201142f185e50ab21574667804f09ea2fbc0c88c0906be2f44902866504d60292236c00900361096066817d241a025c93140058292142c3e687a1000a037c06e817d199e31ac212885b1279001628587d30a2200146674453923e002204fc0090ab6162400d8ce501be) (q (ReplayFast.packedGroup 6 0x183445787878c323c5c7848f368e4b1a442d986a689a31e1c268872500820114813854f8a4e153a3a6c6771f25134647e87a711fa1e1c420883f0ed239c43a688af09a21ef4488474d8e9a507449c474d9f961d340e282f10cfe0e2485644d189a212c449c8cf111c91ef644f803f00863f2c457823f1e4624dc30c85ed28c224e420a8611072e0dec14388e5058a425a3d3d443113d1e1e3ab885e8ebf227c34486d31ea618944984757a892227a3a6c8e512221d347f34751905a398479b89028ccb199445a47398c1e00fc02287388e9b23941c989108e774fcc443473988c614e424947258bd6226238cc041008a153a099c04b02651c3e79188948def010c02286010af1199679189608bd7010402284bf0a6e13c22d5c5eb0bea17bc9b089608acf17bc35f454f897e13c2299c38127ad14c618b86cc8a230e4c7f3450d883a3bc2285c91327e6246a270c90327e62422268c395082912c61c88fe6895f02340678725282111b636e86ca88a7182c9b04383a0be0e0c3ab44258bde3caa20ac23f0c2248d2161c05500a2179c2ef82c2881741c4264851687cf111c1f3416b82d60c0c97943ff806e01248f1435d8e324222185cee720b207e2184c083010e435c091429189c219d20efc2712041043677e93f081631a244e0405d815e01745ee80b1019a2fbc06a8b99249e44fc0d58155021905f6010812080bb02c402e80cd015b00141f885e30cde175c24590d10a4901760be805d019a00141f8866f015a3cf427740ad80ba02c40569075031b005c29e40ad80ba03340d580ad11ee02c40be805d021a17742f29221263504360378671007e19bc0598f1302da0432056c17d016219bc33880ad1fde053a0bec05d02aa03340d540ada4522e8c06a8c6a80bb02c405780cd000a0fc42f1866f0bca19c42ac85d70abe01745fb80f7184a03540708b9d182e014404b885b029e493c89f908d0b7a3054086848b04a2304c60e8377015a465c613817d044e255476c84c907fe30ac0cf844b183e308c1ae833f09ea2b220bed4bf14d626a202ec0af184a02c4057805d0ab2157c06a80e1173a305c0a7818f211a064c4cb40ad815e304c42d8c15060e423c39d80ad033e307a0a7c03f0abe15740c640b18162033c06d80af184a06245d84103800a0fc42b294b1234e0ce45ef40b1971a03545b980af03122dea057d20d015e037c0be85bd00a2216c64e8c570162053c0818199078632e20a7c55f0ab2423461f891917a248ec12880028207037c5f780af02fa216c62b85bd193a17943388c0906ee067c1858cb88163037c2af80af0ab2423461f817d10b6315c028803f012e3c4c07785bd00ba033439d87410e2e02c45f780ad19720acc06540b1993a00fc332896d17a102b602e833f222d0186030805f0f26169a04fc3df083d006e3a6812e800b02c400240098406085410b821105223182002c01b001200148b294ab14ba175c2f184908037077c00d80ad013e0024002948d09924594226840b235e040ca598415009e488c38b83090a8631ac0a78ce886130024002948d099202b400d840b02061054911871706121c248b281df089a46bca59804f02a6014c0a08039008a338421a927d1e8a2ed4101949e881700240ef801b015a050401c809f000a45942058717084a33846378bf3009633dc8f794b3086a3d1410a821319ea1a8464344258012102c38b81df0036027c00291650a8631ac5f78ce9009647bca59814f829e006c056814100721a8467284af02f5102e0ef80ad00120014a4684c90036102c2a190e517dd102e0568009000a5234264916521ca2fca184c009000a523426480ad00361c4c91181df22ca52ac52e846b06124394205841502062fbc2a18bf2882b077c004800522ca006c60485431819102e5bc819116ed0f8634f91ac86133e5c38994830155077e04f8009000a4594a558a5d0bc6175c24880b106120f840ef8ce518e210941098c8883bf0f8404f81df0816085c10a8c6083bf0f8422181de881717742eb809f0612193c4a580ad00120014a4684c90162006c1f085d722ca52ac52e85e30922050404f846b0346102c1af8a73082a114c5ff4425884a013c21a846c895f027c2ad855f040607f48f9446d803602b40a08009000a5234264835f14e6303c0818bf488a7040c5f14425800a47bc66a44158072110c31b84b50f761c5490f440b803600240029165295602c42eb8a5d0bc612440568141291a13241af8a731812040c5f743e1800a1a8c67480050bae1a8c2ee809f0612193c2588a2a86130024002801b089a068c184869f23950c2604f80050bba175c34f865083bf006c04f8a4e829f0f4464040b1813e006c057c0df01ba31aa056c009000a52ac00d809f178a0f445e386a317b1027e004800522ca52ac52e85e30bae1244004800522ca52ac00d80ad013e2f542a18bd0813f02b404f940f00120014a4684c922ca006c05780b10a862ed4606922323de1c44a59870724f902c600d8009015e05f40a080ad013e503c2af8559211a0014a4684c922ca113461f8bb11812012467491ef022e52cc672821108720d7a057c01b028202b404f940f01d60024002948d0992459422694ab008a19bc3388051012e216c78980ef021a054c8d780890fde52cc1018229015e444421a843919c902be05880ad813e) (ReplayFast.packedGroup 6 0x17d408888c70c4e00fc021905d121e090c143838b058a425c47d47d18c5651ca3a8c5ab071e10940218937125623c445c8e770c2625842fa87d10ea21a1c4a147d18222234c1dc89068ea319ec08888d30c4e4174806891706f6090c91a45ab871e10940888043008a16ac3ab85790fa2231c49388ad076219dc2fa875106f60e4484e890e8ea33f9c3a88381121d1f4602180450eae15e401f87d111124c94247488986f60e4444485c90b8217d448987851205222608887d5119624d46e389108fab011402084bf0a6a13c23e8c7d5115d17ae11b94688b570e3c088807500f224ac45c82eb084a24dc0218e7712c219dc2d5811111a600fc1418ead06f6247448b438f884a04440208043071e1f4449b88d3125639dc4b086771076245c74482fb06f6515416483b10bd51f463e886f70222010402188891d120bec1bd9455068e1f54463892705920ec47e9488991121f5448748898bfa0e1c119946b1111223e1db877c911304447ea877d10f31894464482b919e23144618677270920061c3877c8fab01149ae47d19242114c49a86770222232c1c682c9076220ec7e98911068e0beca2a438f8fa2044437b838f118223a4313838d07625104417438f8dee044433d838f0faa233c80b81c510661da485788c28fab189c73a882d1cc251123e8c4250222010c49b88d3125623c41178e77071639d416492b312c11e9e37b88e8884b217c44a87a70cf2044403c801d03f21fdc468861f008a15cc46785f50d120ebc212936f1e522314452837b0486181c91a47a78cf20114796883f0dd23e243d385732102237c0208043124e1094417890f06f63a223d3cf2d10821dbc31383b900f2044400e81f90d121e9c2fa85690f9b07b4a3847a78cf21e1e1c5900c8eaf181430388ac8ad301142b987f712bd153e40484d19dfa4eb2258c901095223ea20ac8430fb24f42088c415113204442a784b11e46134444f86790b5615a448b92d7120d15a62a78111113e12c411f84d10ad220b473086148ea30104021932306660b142f5c3471fa515a633c803f0086517c7c4837b0702460448744158a9e04441cb84148a9f213408884d1113e153c33e867909c215a42f5850b0a220bec3af9455068e1c3a2f5c1110ad2227c27083af274e4b94312880d0bd624ba2b4c37b06fe3f9c285454f909a044444f875105f6223c2a7837f10c9153e426875102220bec44f854f10be4e9c432454f85de044417d854f09a2227c30c861f0eae3c842b488fe8eaf0bec48b8531122915a62b4889e8a6319b436e86030b6614c4354454f8a9e134444f891b15960dfc79089448ea3227c426854f02224e1c42f83af06f6134444c851110ca0bd479088788e1f0ebc1678f7d1e6d19961d785699f963d9c42387e48a9f217c3ab9016884b1a241c093768223153c088884c861f3df436c41118a9e109403b807906b21c3c3328843108220fc7da87d90ed21dbc42f807700ea01e403d91bd113e1a242f6861909a219f42a886b3051e00fc021804505e20d24a3894150ea213340888db70ad2343c2d2830f01b2425a3a8c5ed0082010c0228d471a9a0c542b2837b0c160b149914665913e185679b885e8c17186431d446d8c0611b22a7c4250a9e0e240e284d10cfa154403b807906b2217c268889f0d66010402180450d120d2480d8d47099a36da2a7c251084a01d403c854f11e6182c17688f1059e199447884d1008a0fdc47384a91bc9182e2a788f30dba180c21284d1113e01e446c83af0c1623b479388431f6a18542cd87b50ccb1ce446f46158c5a192a305c6910b663baa2a7c42509a219f444f9017105a3984a2188d8884b134444f8043008a109447493f30ae615dc2a788f311e2166c45386790c3245c2212c89f007e010c30a8425116a199411f86190c16258c20a861106f60a1c16290971205182e44f875121e910962688681113e010c02293f30aee15e430585af0a9e1f3445688b7117614bc79f84248c2b227c30a888727e61d7c96e89088bd7227c021804527e615dc3af859b0bd5185602180451cea20d47b187d90f4e1e1c2bc860b0c291e1e3d3889f12c24b7448146158d6e0944268889f0086011430a87870aee14bc2cd85eb12551e9e02285730fa2240a3c3c5db0baa1adc12884d10992227c03a8043008a01e417686150aee16bc2cd85eb1e5e25a41d28fd10f7117ae30c8f168a9f010c022902c89a313443d387870bd6153a3c3c045113e010c48184e111fe15dc73b85730b3623ec48385ab0c32505c42187d90c7212a4480454f8f4e13442a787cd0ebe1e1c44347d1871a227c1d785fd1cea19ec4198f290ede257ca3887cf83c61fda3c3c89f0d12011402080430ab215dc2b985af12d20ebc1c6861f26de4e9c33d891711e20bec25f913109dd1d7e02289630ae625ba2a7c043008a1e1c2a78963205a22ea2a7c89f008201142f7875f116a3cdc41f86e921ea23a425889130a9e44e23c3c89f0f9e3cdc2f9889f0c32010c0228843107e211c3ec86e90dda0ebc3ff838d059e1e1c1eb863f0b36150c2bb89488f9f17cc30c8689008601144b18577075e452a3afc045008615dc73b85790b5e183445684bf0ebe22cc42284a90dd637423e6c043008a19942b985790c1a22e23dec04b14e51e9e268889f0086011447e89350ae624dc2bb85790b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17649c8475f8be6455a3aec3af25c91d5e01e90708ea314ac80e473b8be24cd203bc01d08a208a47ca401381e2044a003c47325561c040558007002601da39cc27700050b7e06f82de8e3311cc25846f79b320f1c70046f38dd239c41798a7b0b920d8232fc6872595193600e81751ea11856a168efd282d17ae7b48816854710e4151429182b20a4486f4099806e02622d5c38b071a25d220fc70d0f4a0314009841e8aeb08743f6456b87be10cc1fe456982ae4012288c03701b61bca285c43b007a037c0a386f089df139c0ac925c89c338bc69a849b1c6912c606b9258891b10ec2218e3e88df186c3ec87b70946404222dc4570c36127222cca430a5a28ba229c39106550fd61fa8da3078a36421fac3d11c090b2e21e83f8854700ec835426f827e04c2134c4a909462bca130c01d01123dec11486a883cf18042da8574822300740298fac80f7464c017842880f30cdc91f4077807a11cc21d900080eb509c87a406b8bce123a022c67b2759010e6ef8d0d04be36d200ec01d113d00fe0f68584803b114c9f9888704d2098411b83b10c4e044403a8079003a0bac03b932306f63d744068785007e010c2298611050e179c03585ed26c612c401f80450c1e123a03bc26106b609a403582cd0762044403a8079003a0bac22993f30c4e01dc0218045077a36cc6f0807b101a09bc45a81e709c109be2f68565261101ee13082690c4e3984860807a84c309a403582cd0762044403a8079003a0bac229862700ee010c02282610a220b2c28588ab077a23e46d98de11e5a15948ba426184d201ac166811100ea01e400e82eb08a6189c021826126463c6c1bd826f10b10986426845327e62164443806b04d20ec496d87531cc250ea0f3c37f274d04662f683b10c4e3d347848f2680d7007444a404188ea379201ac2f3216d007603b826900d60ec400e822f0c4e0b240f390a710861d8c14f845905463d8412881112946010401f80350086011421286dd06f636d46a58de91a1a31cc418820f04c2033c04681431cce11bc05587010e2a1cfc37a811907ea14ea22cc1e30fee25ac0f6890883cf01dc34489090d0a1a2430186dd12162412035c01d04d20b241d8862700ee01ac34281e70c064fcc12881112946010c36e890b1b6a07144af41e78c6225ac3af87f725b6078c3a9875d1f6d01ae134801d0c6201dc85388430eb24b6c39d875e803b079c03b842511764c8c30382c500d648d4324801d0486246a00ec42504d2189c03b8111008200740218079076e1164479833303f224241a387f70d124bac4b5445984d208dc1db862700ee0bcc1be90c5216e1e0c34186850ec63d7c4b544258c0610920f3c1e708a701dc44c41e7909a0e54229860306f609a436e890b03ce278c46e84590b3620f447c445984d21b7430186271f7a0b14137d09711f1079e301884d0dba242c22993f306f600fc021826f050e19342cd8739091a079c34386851281079e13483b70c4e08dc85e8f5d0fd200d483790b7108619741798f6311be212447488ed08b611642b5858303ce29b2137c6030dba242c00b837b04de0b141348237076e1b7430193f30c4e1ce424690bd08aa17a432284ef216e0bcc46f845711c113be13483b70c4e08dc85f868323821aa2246c01d00f204440fd8269091a0bcc85b86850ad217dc494448d91be17dc474445386f609a43138397072622ac11b87851151109636e86cc8597044403a8079072e0bac99140778222214c42f82cb084a01dc33c867708a624d203bc42500ee00fc02283b92742149c246407b822201ec452442589de0ec421244ef80ee044446382cb11963e244168e611e6e230a212c869059621cc03b86190cf214bc814885e871f0edc2f542cb82220b2c1c7882d1cc21f544638f2d11f50e3e16587190a4e01dc2f7861900864eb4813867b071e210c3ec84251cee221a212c11100860114463892711be15dc817859b273622b21c7c0770e32149c9d6865710110b2e44080770c321c642938615095217bc0888043008a210c41f87d90dd218e431f874d0d7e166c162837b0aee4c8c46782cb116901de44a80450ae601dc134c11110a501de2128077109901ee79688a880ef13bc03b87a71cea20b47308f2d120501de03b807500f201eca3e822f0c4e0e3c359807700ea01e403d882f0cbe20d47da826908de39ac8de4269905e20b47308f2d106a1d641c7822f0bf609a40e288d889df109408886f709de16ac41588a48b5710941c786f709de17ec31385ab116a244c1178387111d16ae212838f0dee13bc2fd86770b5622ac1c0891c8b5719dc41d886489df044442988870762189c17d9455068e01040218e8906f60e3c2fd86771fa6403416486871161109602080430b5610941c88e88884b16ac022902f0c0e0e3c2fd8425022213bc3a888c51226189c1d88677201a1a2447c4751808a40bc1c785fb02223f542f588cf28c2230a277c6b70082010c022837b270e0ccc339806b0d4613bc1c089108b570e3c2fd85ab0ea21d5c43c8381213921e6303887906f648d4121838b11b921e63ab87510c4e16ac1c785fb201a1a1c34488fe8eaf19dc33d87a68ea316ac08888c10dee233c1c5882f105a39843a888791e091d460888687119916ae0888db0871f04441c785ab0ea21d5c84088c711be22b41d886f7124e) (ReplayFast.packedGroup 6 0x4efc4f547a58bda4fac4f547058dde06fc18e861105fa0bfc82a91550bda283c43a915f09521e942ce9363142625ac4cc46ef93aa0d040df82010dde29042c9898c8ddf0d040df909503b2149c5208a37258a27ec29b8a1920aa0fdc3f887af0e76282a2dbc6b5046e187497793628b2708cc1bf8fcb0dde1d7a1a0c31d0849080617d820113ce270452886730ce219b417789df0b6e1b744f489e50d121f9442188410fb21dbc52e87050b361ab41a3831906823bfc0f189e10bda16744f185930c5e264ca1a89d88e0b0bec52889c10fca210c3ec861922be1c1252ec2fb14a227044ef820113ce16dc4f487e5108a1bac42187d90dba279430c850314ba276c53587058e0a275a535c4a90a52151a382c2fb0402279c29c90950e0929762db82fb14a227044ef820113ce27a43f288430fb21b744f28619245e1c164bc85f3059e18fc25389d88b6f0bec10089e7259225e44ef89c114a23d3c4eb89e90fca210c3db87d913b22774312913b2832208420b89e50fa2278a100c2fb0402277a160c4050065080617d82fd14a227044f487e5107e1ba4420876f10861f6434486b70ce219b417785b714ba14ac2968a6d13b6275c291817f05823dbc4f085f50cee20bc80b89790e0a264c3138a6b040218ac75e822d1f7621043b788430ec6373c1a0420193c608040f68d7b079a0d02535c9e50dbe29ac9b147058ce24dd475f89e513b24fb44f142c193d21adc2cd82c113261c144f286df0bde186431c8a6b8a86368a382c6710b6a4b3c4f0941d12f10b062cd87050582278c2d989e494bb1ffc813897913c241242cd85b513ca18641608a5d132516de17d89e913821a2452882fd077a29ac4f2862d13821a240cf81970dae20fc3748a6d0ffe409c4bc89e105b608fc82485b7057a16b40fe4a6d8a5614b44ed8f1d13ad29ae7838619108620fc3ec86e9285a276c52e852d13ae298e0cb8f1c94bb17bc3ff90270d7e25e44f0837b2825294617d8997932e27041d789e8932f0e9c1d589d492df14d479c496d8d0e272223cc5f10fb21eb423c93e70c712006119880092d718bc82b479784660e1c3c24705a08a3cb2139c273036a076a2b8c49b24fa449c210444f88660f7c24d914508421e5c38242b183660ac402a844f0ae23b549db8465229d25a60ae85168cbf0bcc1be867b0cbd18de20d86371195258e7ba83d509ff04ec0a484fe903b141474794168f8f154c34585050972107440e87c71de125861d989d492bf3b0434e84ec92b70bcc17a8aa2923f14dc48f8f6a929f1a24342868715a9252e07380889293167458e421f80aa087c0444945895212845034943945627c42518a009283097c49fc565130924f61578dca84d309a45768b0084d309a457584a715cd24e634483408d5f166c35749378aca10fc8494935959a0bc4553493186020caa497c2fb07263a0a496c4a920f924ae33d8385286524a623384690065249e9bc8f3692431b4448fc5d91cdd2476179837d06c122ee23388ba923714b448749178cea13ac1f88004922b4a748a94913945e290425489fa9223186411982cf07560dfc86088e3217a203498f490f875e1a241c082f512131d74961882d2271241e34082f31e4124161c682332169240e112822b065d24062ff8f0289a31344a0b48ff9dfa1ffa47ec3ab1e0a39cc83448fb864a463a47cc0f1248110de09f843709ea143a479c0db24b123c61d78e6328851bce1c286f291bf186c25388de91db496c239910c91d303dc0b2401b8ab219d2008c20722121c2c061800f0022006a473cf6f0d323eaa472c2210655238e1198619059e4e3c97c48e18cba517a46fc54726ca18e2240c481046e1ac42f7861d059a1afc41a882d10721d8c3ec85d31d261bb4150829f26c64c2481e83d707a6035424c820b267523762f79077282d236601b803b059e098a469c5b5209123461c083ab1e0a20fc73886e90d7a19747364753a1821d4c3af48cf875e4dea466c037007a115c2f884a308f9232e4148f151fe521961628f0c8d5f0d1c35743b987722192464c67b215d231e306824307224c540ec8fb326210e6e07b816283ff07fc1008087006210a200ec01d073505d600e8174918b0074a4a48c3803a3ea207cc01d01f1230600e9476917700749ad48b9803a3bea45bc01d25c522d600e8e949167007499b48b1803a4cca457c01d255122b600e8f7a915700748d948a9803a45da453c01d2045093e00e824e914b007485c489f803a399244cc01d1fd9225600e8fe8911f007472d4245803a0912444c01d1cb9119600e846485d300741744887803a3c4a440c01d1d8921e600e8ec6806700740194089803a0222020c879008237c42398de6808311dc02048799a16341c2388d0490cb07b443248739a22096c6dc48698cde4f2c00246c18cee1b02432c5851e2a4dea209c6250d0e1b4c73e8fb8861304f409741d78612020c04381231f9200bc0eb841285bf013c16f485f82b2437a42cca990009214e01d94508bef17dc9a6484d8c0e4e92424c60727711f563ea80048547013c151445b8946116a1c1c233070520f62fa9460898314aca2343e989820fa2009c139002520ee0799240813f10cc04f445385f6114a03dc44900f520ae06881cc8c03180453144018c0a10023f4c15702b21aba3eac10f16291e9e17993d88f4b)) (q (ReplayFast.packedGroup 6 0x2d661fb8b58969f0fc42b94b4d87524f8a5a3c61f28b12d0e1a488f08bff17fc85d4b359c160f1c71b42a985520ad42f44571886a15c2211c3df0866108a592c70712b92c26363853c883f204c20f872294a303dc8e9436385de08045288362800f036c00348c5830e23124adc1411611086e10d8f18926b256c49a4b1b8c06242a488c5f1122115a607f8568962b17bc9f54af98272412a2dcc0e915f1028e10280a283ab16e40ea4b118be2456a04cc0d701312c2e2fa94229613035c7cd4a9993b6277c29589e6917f1a244d443f59bc6358419b8dd886db0fd454c8de283ff162c0ff417586da05d433a45b1812223a22c4c543117d0cce7838f090c150c161f385b10b110bf619982fd065906f69188305037a0a12494c9291cdd0b0602a81bb058107560ea911a960f18644a78b01a28e18fa56fcadf13092be68ec912095df0e7c1ce8281065d29f606a80e11a5d036606c80db1be50c86190822521c51fc66f18d611b821fc46a54439953e33a216fc2df051a10e453e4aeda63a25e41c689e68aff15fc6fd4a999b120f1c6ec479b8c262a64271848e8aff37042bf8dec8c87190c3cd43ef8bbe175407483ef20751e963d28e5f1b120f346ec426181d60982575c54305192b9e19286a895cb09ec9874ae3a89e37ea1afc35f1a952b861ba839e95bf16744c34011827a0042035c5db00d52b76a468acc95ab150c9a74ad386ee0a5c65543a1a5f60e82566c5d70bc6122a232c5d70bc6124a1f7c4e322010b0623282c107dd2b2e45d8e6e954b0e04552458d84e209fc2c64ac980e601bc28b401186720042563c15921a910e616f8439051916ee13e8fd885230a4418f85ba958b08a449f4ac3834a1d5a560c9950952267255fc9a9136e263c4d592d91379123639a848c95670a4c6c68d9d077e364a555c11d11290dce761837307392a9e25388709547175c2f2828a8af31564273857902b23b74870829095434a3405c47e58fca12323edc53313c5050e3ed8142953f18c44a18945094e27aa216c449085916ee0ac8fbe889f00142dd8b9d184a308c2278b7a9533184c2484a938c322cd2543cd631bfa0cfc6e14a858bb24d021f7c03305d20fba21cc43f087238f253dd3650c7d0a4e53d8e03078637fa129c253052612ba1afc14106bd29fe33d945e94e749a48718a7294fb39342198e4294f70f1c1e68e0e8287050c6a0813d1a8929de4b894c513090a0e0028283170231946388941186129b65368e031ada0ce46e64a6d94da359419a8d5e94db0cdc19f8dc48e6b29b46ff83cf1ba912366c18d8d0796364a16fc0df03521cd439b86f505be1232321c0dd0c851e6e3cd86428fb705043ed479b81c21e6a539c55f0ce929b61e683d11bb912b601d8565087e12b24a4c949163529ae2388b1a94bb176c123823f2571268601c920892db43a4415494b887623b20a1c143028204e46ac493f80a2252a439cd751a1a1c646f447f1867e0aaa067c7f1019e036c06a8cfa819f34040678d1e8fe3035c06f80d119f91f6e0a3813b1a851f5e02880e30111190e8508d1b1a5519063208def1be919062a285411be1170632185c10c811ed62a18df28f4b0b143d28e5e8b3318bc2cc47a5879e0f2c6c8479b81a6347a3a9c057088e0222382c25b127d0fb619e842707da13c20bdc04f02f50fe6389850a801b0504911835f0e2e00343cd83f88ddf057407281aa8ccb11ac264925e8b9f175c2f1848e813f126c93e9127013d164e06d86e70dea1c1c3809255094202aa05dc277017514c60d98ee088f7035c02780988683029c23d4297a10e26ac1bf897480230a5c008431d863a0d0468b84711a250d0623984751c8d0c767228d1508ee394a12ccd2f093637b2003c43b000d010e021825910e50c5e18b831d068248bc50a4341862e0c7451590951482281c29c89f70826288218ec31706331b74964431785fa08043368319063a272c51589830c0610940f38fcb062e289c3c186a91f6a166c1a08f6b141d0d063da8f4f13e10c7618c820114a20c744e889891f963d9c4238a0714424dec520431d9e9e19b430184251ed60c5c354859b084a0dec17e81e70a62080452882ef063a27544e789cd1386271c34287b50fae173a18ec2fd03ce14c41008a5106823f2c4c2831d12f50d063c18f671f6a211c1a0868d0b2628dc4fd87b51431164e30f8f04868328c44fa87b514250c764bf89a112f90c6610086dd13a226243328a4085fb08041a086ef0e0a0bf44e8866513110bf638286ef037e08043a987a5108a1bac42187d90dde1c1433686710ce60c6418e81bf04020bf43ed83010d5a140c2c98985130617b44be8619094e18fc2a687e5879e0f446ff47db8f4a1bbc4218705063a080495185270a7218643ed897b130612a423c845712f91f6e0df85928f4b1c1437781bf0402454c3a9c61912ee08cc1bf87528e0b1bbc1a08a510f4a2744382883f28751c163d286ef12da1f6c0ec87a5139a0d044e886ef14a23c1c42188450fb21bac38247a5840206fc18e83410dde076484a86110f4a28cc7b6883f0fca14e44fb47e58fb641548aa8a148f4b1bbc10081d9212a149c33686710ce60c648a98843108a3ed43ec86eb0e0a289c29c89f322be166c3568503277e280a382d0950a724254293866d0ce219cc18c870513e21e942cd86ad0a06) (ReplayFast.packedGroup 6 0x28bc50d868712be277c51783ab14361a1c0b08a01124224dc7f9917f107e48bc738937294af14dc23643699ce60da2485ca1b145e1a1c2818a0126f6242c4208a290f921432497ca1b145e1a1c5008ff310821f247788417125d1a6634a86990c95257e507861902c205cc56389df126e28b42f786792899253e37b8e14926f18641d588fd1e0e26d441f8e712056260c96483970d460bf2497c7d1083a28a2490ca2d145e05840b989df272a1dfa3aec75d069243f2008c0d30021245e2ec85df0c95243e33686a8920b12fc2728acb1f7d22c629b89208b7716ec11392f4911319bca5c80048b9f00141f885ce90a30aac87283ad164a1c423c7c8a90a491e06338866f122d076e11181da836b06d4a43476d811e024467f40bb817609dc01492be878749fc6ef83c31bc51c0e2d88a79213d0c2619b83088d771db435d46d99a7e34ec2a28d2289d719ac2754369876e0da223bca9f08ed19063208d870db2360a37fc6870d12272236cc53f1b09191e3498674882b1054a1d45e78c8e179c29f85411b39091613f82448ce7253c36b46478bce38cc2a18d9e83ef07dc15e45e79c7238d42a28da08a43214432740a1814222ac7a840a1836e0282279c2cf008113b64c18241945626d496e89ca8143028412090f1084a1b4430784e193be28bc51589f11222260a120c1b704810f9e49781972541090612080a086430bcc1be936884830c844f4832121e24fe412043219fe243c419083e713ba109413484ed0a0a138472744ed94b22bdc5748af12836505a270c52913ad0f9e36886cf097e176430184ed0a4a09a407e819715661a5c7ef831b1c750c863c783ab07ce4a8c212824106fe26041bf89850aa20eac35986870dae210497684b90cfa207c17a8a57064229521f3d2a30da212fc77a900f0482176430183e706fe14940cb8195131225ec4be84a91a3a13842a08e32864312a4294881c8483090419040a1836e13cc05086df145a4e547148521160a116440d8b2314c6465470a452193be0eac70a852114c6179c41f8a1b0d0e2cbc78245e78dd228ac50785238cf2517a290c9431c4513de2f78619120913ce05086df039d131625f84ec839f073c6d740a1836e028208fca1b1402289c34386250bea45f2050c11f014213cc2628a5b15f62c1458187ff105a39847f98af2898b028408f84f302ee32942628b5316c629c45998523067a15cc8078b5b167e19dc25c8e9b15b513166cb84f7098a2d42279c11f13be181c050811f272613cc2908b531666148c19e8e170ae62d6c360882d1d26403c59f83f71646118c9ba8ecb153a3dcca1e903c8a47386c3e886fe8a43365c27bc3ab1c2606743bf84f71ad113ce7128b5116c60eac709819d032e14846b484f309ea118c73f8e1b1d963dca290ce25201e0cf40ce8e1b09ea35a227bc90f1f22037c71044f396a22c8459e84f51c360cf470b857316b110062fe89048143047c4ef80a10802047c27984f716a6116440d8b231e3a4d740cb816d02e2064419e84050066147c54e83a91c22359c27a8e0c8a3f091ca1844f78756260c50085fd0c4a2002279cb5116c613165988a6f07564dec41f8e711f962b62050c11f13be100408f86b5098a02845a9845910362c8c9ba8f1d1f562a740b0819703222d6c1d4903d191e38446b386770f0213cc27b8fb1103d02862628401023e0eac3bf816101424a449ba8a8d0db220fc37486f3105e26d4263c8d3144d028630384bf1e3a39bc2f3846908ce1c0c05084c7201e483c8d444c7897e02849c144c5823e28b2200d395023f06dc200811f15da0c82201c8c10d4d10060db824115da047e08f81b782e6222208fc11f036e0c867128d970a8a38820dbc11f0c0e0c842f385df08c611a438181b705b6212495885b31d510c8608f92cf036f515c0e983bd036e3682138c211126d028605084ec83f718b49f241b7878638e42a28e34823f047c12040a1897e181c73785df03f602840db4241964e15042a18e1e836f181c12292b10a3e43cc34985b5064219d208fc1cf036e130426284bf09d613b4303811f1cde179c2ef846908ce1c0c90781fb0c9e028616d80a1239d07ee8c780fb1161047e26084c5097e13ac19e84ed0c0e148c0cb92cf023e17a498886470801047e3e885e1048209c445a864905c20b8c20181fb1db22d74559811f0a8614fc2998da71afa278a262ca990702285a138d2b10d4209c2200c7eb04e3131413883c1077e35fa138cd8b079636020dbc1b7039d074e1d583b11325073e7288dad0a7e36a20dbc1cf032e14840b681b7116a074c8198b6883a710040e78521036e09c40e944c58a820f3c1e68dd684e3178430390eb04e24ac435084c483a7181c75e92f70c8e02d414281d301120d5c26241b78c0e090475e8647050a407c0db8b691c76257c262cab30a8614fc6c78d9e839f181c78e8e7f16d219cc33584c7098a073c97b80b3006522c645886971175073e0e7945296d314cc54c4b67837e079a5a4c67722f92c9e6ca853f1b25197e50d89b513be197c5174b0f8bb2177c3284a4d949a14ac2968b0e949b2c9c2948b48895b00142568757187925169bf8a2e88ef25144fb425b861a096c5264471800a11dc2388b8c96cb1144327436784660d9a219c005087e10cc66a4b5796ae0fdc58f4b61873e2d7617082e30111))) (q (q (ReplayFast.packedGroup 6 0x1b447a45998c46166208fc2f10692047a00ec1730039234625488d08a1b1a2c28648d194f6152a458c92d282d20c6253881c8f471b7458d472582e622c236dc3b7253e4f8a357c4a128e91616250934a885b10b42c2465f8746377a05ec0bd27fe02fa2ccc1ed075a0bc41a487708b0b3dc42174521875a188c823451d8bfa0b24117826489db166c269c62f0b21131e31782be89331a1c1d5937b0f0220fa248c3ab120d12063d180a708aa1242123d3fb26c507de12381f688fb0544894416f876205ba20dc4b90d6a0bcc34090a487cf16bc20d900885430eac3ec8763046e0b349b193cf09320a8218ac1d928f50b0e16d8f79278e4b3c9278ea91509047e34781ed075a3d942c240f58692414a022c3a9090100d607a8035023e01144da816b87261092022c11f006a03d450d8a2f008a1acc5008ff3108205ac50786dd09721a044e5872505e24ca4514416b82e6257a08fc03502d603d41c992e705f628ac5178a1b0d0e22140b9811f1fe206dc836912306ee291c53085190a42516c2f085e50c8e4c1c583416b81ea28bc01a8a1b0d0e13b408fc17304a20f9a01ac11f01ea00d44ef8a2f008a0c649b389830dba1c944e58e2d145100d607a811f006a0e642124035936a28bc4ef8a1b0d0e03d408f936d006a17dc4ce411f823e277c5178a1b0d0e03d451583ab1e0e210c3ec861902d60dec9b38ff113e217c4161899d047e147489b84d2858728ac4f885f112864d8a0b5c68714560eac78388470dda20fc738816b13060b3c471891120564d641e9416b8d0e28ac1d58f07107e39c442187d90c32425491783970a4e14e44f889cb0be21e147ee822d133a44dc28e8598823f277c4da82f3145e28ac30c80f514361a1c02283ab11fa4db4783915902c200d4961883f0f5239c43c08f25123a283c2e885371e3a280480789f112860fc436d84af08f903d616180f502d60bec5168a2f14361a1c0b9937d262a047c4ce89830c4e429c1d882c9045e17f4421900d0eb219dc1328b67144d0b0e5168a2b0bde28bc022816b01ea0bec50d868702e64df498a811f0dbe2674523898310620ec4357833282d728b40b589830bfa277c51783ab10021894500416b93be03d45168a1b145e05ac9c983ab1e8620fc374882f098d05ae0b589df01ea28b45178a1b0d0e28ac30c85ef289a234433c852714b2283a0b5c9df272605844ef8a2d0efe28ba07aca2d145e286c34389b5058605ac08f80f5130628b44da867b07464d244ce8a83271503d64a289cb0cf628bc9288a2b06920bc450d86870d6623fc9d48a8d11e20c3c420883f22fa03743b486e90b860c5435e80f5103d0b0e0b9816b8cbe28b200ec01d02d60eec1618f3a920b14dc80746678692199a47fc173003a05ac1dd92cf058709341614829803a0924a1842c388d2119c16180328bef0b6c00b92cf0dba2c3a2e5c5d10c6d16667b187ad0d0e23fc25c85cb0b32128ca3a85f716a916664a488291639147684a869112d6166428e88ba8b972b3c59682f50cfa172a47fcb0d165223fc348862f08df17c423748ff961a2ca459c84a328e91e0625c84e08d3319a43c044f18dbe1a9a20dc33d2321090612493b4823f4dac98a8a9a808b251402282410c061b7408f890b141d090650d811f141e12e40228a2f1456106c4c184f113be090451582cf145e186450d86870da6210c3ec85f30c7e148629c894289e30b3c34386190da6211c376883f1ce221043e4823307564d9c48888e306ca258c8f083d68837286c08f8a2f0d0e011449082510836277c1f3d40b126e0e941f3441b945e286c3438a2b0c321b4c41f8a0f09720eac20d9095136a13863408320883728bc1d5825114361a1c1f3c5271456186436988430fb21eb429c8a0113e2250c22b85f126c61b6c257847e823f0114490895f008a28bc4908537023e260c20d824187ce090220dcf1d09c1047e5178a1b008a28ac30c85370d0e1b4c41f8e710a2624843088017281643c484a86cb13be0dec4da869f0d2a0eac40a891d052226742e88a1b1e3a28041f689432016106c51440458a060114507892f145a283c33c8a2f14361a1c4428a2b0c3217bca0b917d107e0dec37493ad0a4e06dc9ca40458d322484022811f09e228b44c185fd110a223c2908375045e0eec4ce46999242011408f84f1145a260c2fe89df046614862898a2f0d66286c4908e6f140211541f587d114524cc49cc44f1930628b45178a1b1456505c41f86e91cea296a08fca2f1436011429384f1145628b42718573144e19dc54d811e89e3260c5168a2f11fe505a022c4c9145a28bc50d86871242011453784f113be50bc4da936b0cf6272c4a2834905e223c4a218841108e1da43b786ed062a0d0c1e980dd244d13c62898515110a2d7430389211e3a12fc7a88e6f140227c434c85df08ce17ec2788521120a234c33d89b494df28b450d8a2f1456505c41f86e914de50bc87a89b494df28bc50d8a2d1456505c41f86e913be4a4c52dc9b514b3221478e84bf1cde28044a184551176106c3488a28808b28b45178a1b0d0e149c2718045145615cc51385f50cee25148284905945e286c3438625289901165168a2f282e20fc3748045204e26d48178a268d33145473789050bb2177c34c495f8dba247a49bc39520f1248649b851b08da248249bca2b02e6) (ReplayFast.packedGroup 6 0x2940bb80af15e2083407e80ce82ef19c419788890622254207ec20d15e200141f891eb0c6a003426a8a4912b1033e052814b000a00f425580bd91060a3205acc75185a0f3c65740a5814a02f40c7855b0abe055c8c491f901fa02748fe80050ab2435426480b51546033c0bb91a306ae529c350837282ef2a8c00283f10bc6175c24785590abe15744f88a27110a260ca6b94c70066070c12f808b16f62e3c0a48b04817b00141f885e30bae02f424781770d3205320bbc0bd014a47f4002855903d21a840bb835706aa529c5518373880647ec4a0859e86ab2bc48fe8157000a00f4338855b0abe0c9447d86c706e60e8c3ea805d0d72200c1288fc3151a21fa0bbc1e9000a0fc42f185d7017a123c05291fd0bca19c41aa8377154605dc36e80c913e2277c4c189111455100e55180050ab229820bbc0bd014a07a41aa85e50ce20ddc0bb435582ae0d1c338855906f60c943638373144e28b43ea83a5058a3f4a0f4c0bd234607a42f2867106ee175c36680a502ef47f4551800507e2178c2eb848f13e205dca6341e99276029205ec00507e202f46138c2503d21a645668aff23ba30a20f4c0bd014a47f400283f10bca19c42ac81e90d4225c442c8377183a27841c0837f146a005c4c241e9814a468c20140bd800a0fc405e8699159a053657f8b22817b1ff435080a50bba179433885590ab6157c293886506ee053400b86dd017a44fc06483552312501415e816f077a07a457e8cbe829b02bc57880a523fa00142ac814d242e47ec2cf856512bf28d41c089e08b3f31042a28c3e829b15642ad8a2d144e220c5149027105a3a4c0a684c9272a001401e8ca315f632ac2cf8f8c829b277c05291fd02ae156c2af8fc9029a0c1c35c918913964e547e58af690cb02943fe86a110b31b1c56d47fd814a468c7a884038cd21a9c541859b23fa055c2f286710ab2156c293895f145a289c4428a290cee100c515861712760ddc43285e50bae0a1456c47db800a0fc4334866f0ab2088c1918a728e0b00142ac8b87186e1c1465547d58bca175c8da87fc89572b2c00240a5814a2bfc25544cf899e135c5e944ab814a063600283f1159a222459140a58a361f5425591a30d420294444800507e2178c2ac85d70abe1f6c84694d9091e06323edd4a70bca19c41bb8af1111200141f885590ab60cc414b80170a7a1f6c8ef846b12e202bc8f591fb0c6a167c42c800c90ff1bc47cb85bd800a48b49218c0886af2c5c5bd40a58bae00141f888890bc612ac8d186c70d421f541138af1150e00f42f2855b0abe14f42e7917b0b7a09ec05b8b2107462b841728027011601241ab8803051e04d4052805d12c912ae2f2867109561a84507837710fe2acc4ef86dd2725283e255837b0d8e22242ac855b141e289c5148a2d0cfa17d45a380c8964700142ac938d141d2c865ce8bb10a8a2eca587c00507e2175c2af822325711f56a648b0f0d4200141f885e50ce2175c2af829906ee1f5458e82232572005c36f4b1d8bca19c42eb8331050a0a5a559c0050ab2156c57e8ab2963702bc61280e1182d2c3e8d184ab911200141f884ab141d2c361e68c86886f309c5ee843718452c2655185e50ce23b0c581837715d92c1e609820518292c165788005007a1bc47c68f9719b6496c5c74b03954600141f885e30bae123c2ac94c7186e27cc4d681c512f52bee60e814919452bde61b8853189d2a0e2ee85d701d62a0a3eacca319561f545e54acb984e2efc7d18bf695672d7c677487f800a328c5e58fa31805083656594bb041a30ca35cc87f1565052e0a586b9184d2bce0278049175d2bc6002843b087a336a543d239248d0c4600283f10621268600283f119e612ac6748c7517b205140708a87134115ae37887470ad52bbe2728b0895d30a0418049318ce215642af853d002e1b1c4984a9d800a00f421e814b20c929866098c1d16f625046154955800a00f48328149153902d648c82950a361a62059c14d0a7a02cc05a856314c247444aa86de95b7177419283a304f64ac414c4ad982ee32ba4afc5d7002e257c19286cc927719a4353822b12752266334866f0ce2061444c4acf8bca19c40c5837915dd052e0a5814918312b2ea5d8c60913f227c1d14ab3984e2a7609f8bdc951b01340258be0950f08341038c2e95071944a49427784ee457253dd1c7239d0a56010806f024500460088337052a05bc5444a799496526c4c24a71a70219c42ac855f065e0a048cc81dc913323c40c4889894df503c7a84a618bba17940cf93da824f049c60c813d17b9049e09d814717c902f605e8ef5024d12ce21a8421202a12ca335c66b275e1b2a12dc47304b524b630290ea852b0a544964a5b841605ea52cc039007a354219bc337150e359c19c8dc8826704f4099409f9be637b46978de9013e35d2523c5db1f89257e05e8ef3024d026e075809a866f2a1c19b83351ab9026e0ef809a926f162ca6041279f92049c03e9270852b0a5449b40119bfa00446ed495585724f1c89f49139c9e355426a8e4084d309a41d5891282670cdc09949458b5e3a124a1c3af0d123e7479a40119a62359c0088dc8926f0a6c69241c192aa3f2483d81c1267105be1d5816e925f0874773492d9b7e34a20efc0eb03be1222490d491233a06aa485c15f0a2d23d67308e9328b91666346859891e3)) (q (ReplayFast.packedGroup 6 0x292c519400b8012001c00586a3243102b600b86710ab2157c19681e107c602964d689bb136a254c2548ce4801702d4004c00507e2002c00480a514de1192052c007001209d40058ae5015a1a7c0578471014902be002855919c2310c67a8b910aca11cc4f940ad801202b400381590cd202bc3548ae71fed02be2ad80070016175c3658009015a2b940ac855908a23ac467b847110d619345b040ad8016001c4348add001621a40038009015a1a8c2be8c49159202cc13a80ae8167005c23682ec815f19c4197864d073902b600588690bae1b2c0048b2315ca33dc260847113d9029600283f1159a3d4443588aa8013175c2ee80a50c9e2c6c005800507e22b342ad855d000e50942ac855f015e1a8c75d91ab015a03f4264814b08e2002405986df002e053453b832903c105360028ac32965052e056800b000a0fc456691ff1d3d03f60ac91ab1d76175c2ee864f000a0fc49088acd0ab61574a1285590abe15f462486df158e005c5ff92b9041a0dac2388a770166150ca5981a508f62e32059c5590ab6252458f40ad814a001c05786a32356002c75d85d70bba193c58d800507e22b342ad855d284a15642af8869189202b423880090dbe005c95c8a770166160426b8923095902b6003800b10d215f405640af8bae1774052864f001600141f88acd0cd21b2c354890d19ee02bc434809d1ea102be52680af167502de0028559142a28cc1fb89f68017001c00283f10cd2178c2eb800b02b20b5c2728123004e03f405b851708a2123c57786a881fb002c00382d702b2139433485dd0bae145c2288b6505321aa2057c0050ab22d5a005c00b0ce203f431e832f0cd202bc35480070d8e032436f82c506f600141f885e30bae0e8c1ce827b05b60b8c1708655091e189c29e85130a2a2d748de909710c502ce0a080b281fb19a400580af0d521b1c2eb85dd12cd033e07781348167051c5e340af800e002c34f80b30a3602ba059c5dd0ab2175c2ad863d044a1944a3f40af8016001c34f80a50ab61574a1280fd000a30b46748c4717b23044646820f07f24222052c00b07c2001a00ac5e50bae0a1c00283f10ab229e2005c55b0aba001ca1286a50d461f6c00283f10ab223542158a4b1461001e0058007000a0fc42f185d7002a1a6414a8919091e053200ac51b000d002e00580070a362bfa005c0070a360632003cf51000e002c0528a810b3619a435580150452192408b8495089602bc059849701fa0d5c00283f10bc6175c2478af10a4e052c1288017154606fc0678c27184a2fdc61180db08e6490c04783df1d3a1c0488588ed0f223ebc28285852479033e11e8017000a0fc42f185d7091e14f408e80cf112903f6579885b0fdd02ce05780a5150219a43558015022e112c3249493233e001c00586710ab2157c846832b0382463c09084c900ba473401388f7017211ac0598c27160e308c5ee84f5153902ce2cf80b3041e081462540b3829600143ab856c815f00540528a810cd21aac24b80a50016001c2f2867106ee00540578a810a4e166c2ac8017154606fc05940cfa40204da059ca271f5e28b2057c6690d562a0432482c50b3619c42ac855b0abe42345138a2913be28ac19585ed0c2e26d40e0863b07062c2c4c180171459005600380a52431001e33480a50d561b1c54080fd0cd2029435586c700162a04547814b000a0fc42f185d71636083400a83a3015e123c29e84c9023a02cc1ab8007149e3092059c883110a2c140458886815f19a405286ab00161b1c00a83a3060e2a04547820d16362bc40a58005007a44fc0578b2100923d143bc80b31832305c1a983c5183e158c0ce87e681672bc4002803d00923d1439786c70c6a0e7c1ad8166815f0294005801515022a3c1068b1b15e2052c002803d0ab2289c4c188830dea1eec0578c27184a305c7c682cf07ee12d2057c88315e202ba00ac00b014a2a04547820d16362bc40a585e50bae094414380cf02ee0c1c059811d029e2c8400a8c1310a6158c60a401595e2001401e80490de21cf47a2872f0c6a167c04881c7002a0592059c177014a002c5408a8f08a617942eb82870cd21aac36380b282ef2bc458d800b014a2a04547820d0bca175c14380cf04a2166c0a586690d56156c2ae918f02ee309c5fb8c1717ba012c0c784c912aa13d49358c22831f309c002803d231e2f7495d872d009619a4052814b038218c42d882d5173a0a3c8e3417795e218d43638005007a1794338855b073a0d6c1bc83a50192059c39686f5009e202c44841138ab2156c4db89b9210626f2067c2510cd2029435586c700162a04547837b0a4e166c0a58005007a15645168a2711061b047d78f450de220b43bc87370e7a3a4c067830708a6071c4ef81b11eb20d4c0d48c18819f001401e80a50296220c7a287d30ab62a042ae918f015e49ac21b40af800a00f4146400b8a4e033c0529219014a2a0433486ab092e19a405286ab150219241628671065a340c1f185e506ee22242cd814b04a2005c0bb94a700160c445528ab080172bc4002803d015e47ac31a859f01e6044c38b87130e82002c10784ba8017002c37841778ab2156c55a8ab7155a2ae455d867d05b9033e33480a50d561b1c444800507e2178c2eb942b0cd2029435586c711122a042ac855f0a7a11ac07e8ae9019d03f632486de819f) (q (ReplayFast.packedGroup 6 0x3dac1bd898f1332241c4cd416fa21e05bc54483a7151509861c0838e84bf0dec366403f944a2754505803f1479077e2e289d4800b00140ef409b800a026a12dc00508f9091600282c2847b001493b4229800a16ea106c0050a3d0816002864683ef00148bc41e9800a0a420f0c0050561070e002885e838300149ba41b5800a3af20d8c005259d063e0028ec882130014084418d800a49ea0bec00521fd0416002810482ef00142444175800a43b20b3c0051c7505560028edc829f00142f4414d800a19d20a5c5ef27a104de3698f530d0e287a093c5ef0bf627da08bd4431389044e2ed85e10c95040e31693dc82031864a20856681fb001417d9179206103e6002869b223d0326002827d055102de785932a816b18643128a06816709fc98740af8c4e1b6a056c3810efd001e30e8006814b0dfc47140858c5e07da03bc26d0369017601e840a808b01242c94017807609c200ac3810089002e16287e4801317f4400400787523bb2002c00511e2001a002c017000a001c8b18009000a001c00585e50ce215642eb855f21f2466414481dd06562c0c8cb80148017001c49986a50bba175c351864b121a175c00385e50ab2157c87c91990512077405740058012002c0028a810cd21aac0038a5300ee329c64383cb18dd0016003866900161aac540800900ba001403bd103022d017600385590ab610944904005800e002c5408009000a0fc42ee85e30bca19c42ac85d7233243ec02e848f243a0cb407c8d03057a22ac1f18377157d0176003919921f600242ee85e50ce2175c29e88ab11120ddc0c281892442062c90e889500220a2403b400b802e002c00386a1001200141f885dd0bc617942ac85d7220e24cc074903b0c9e0a2458782830e0a017436f4077823a0a5a02ec0070192149c0d1855b0a6e02dc5918a9f15260f0483f40158012001c2f28671118a0dc458e400b8cd21a9c00391031185002600480070cd2002c00a86a921f2173c00b90f915de22ac44c40158016002435187db000e43e48b180148017002400385dd0ab2175c2ad869f00ee1944005947e802f1dd4003400ba332001a004c0090cd2002c3568933000d002e004866900161aac08b8007010a3b8a005c0071266002633485dd0bae00243568fe50c9e0a6434c8abd0bae00247f285dd0c9e0a64005800507e22b3434c85d70bba193c05b80a523d1002e00283f1000e175c2ee864f05322b3400b4009800e178c02e8699020201740058007001219c42ac855f065e240c0ee828114a623146378c87078a32f202ec00b000e19a400486ab0cde17942ac85d70ab6466436391030b7e01740aa921d151e230414385cf01ca0e7c4988175155501764448a710b9e24c2005c66900121aac0038d0300161a648f3800507e22b3434c805d015a029623880a513d902b62f285d7050e00141f88acd18de321c6218ce11722096c5ea40a5899e001202ec007002f03a48cd400b8cd219bc8cc86c7073a227c0ba921d159d002657880070ab6157c46186a11ffe09ac0048307064a0c8c8c489a08013001c0ad91a4800f002c05986710012040c19594d904a215642af908d000e03f434f801700aa02d402b8433000a00f4023805300ba049c3788713014a3e5c02885cf089e02b491b811308e22c6449285431719044e5868ca6815b001401e805d024e1bc47cb85bd246602b2081c009001602cc00380fd0d3e005c02a80b500ae10cc002803d008e014c02e81270de21c4c052806f02f9029602b805500a619c42ac855b0c7a0cbc1f188db11d623bc08188d7191232ac47c8bd6802f002c05980090226001c05281590bae005c36880fd1ea24354289814b0dbd044e00580090bae005c3688007014a0564859800507e2178c0908b09004e03ac5504017800e0294059800b0012005a05ac0b5042e082c62540b59912082462e40ad800a32745c387191805005e27286710ab2157c8cb832b211a536400b85cf0a790296059800b0c7a00241f18671065e00141f880a5159a21a40028559136e26c41fb89ac814b02cc005863d00120f8c338832f000e03f434f800507e2178c2f285d7014a123c0568017084a000c4a98ad2815b02cc00580090c7a0f8c338832f0a4e04dc1d28113019102960598009000e03f434f80a5084a02b2052c0070a7a144c28a80b3001618f400483e30ce20cbc00380fd0d3e02945ae930f016904de09b8c1f18320efc60e414b8ce20cb419581591f0503f60598009185a32bc1e68c8c816b26f42d58b02816703f400386a30d4a052c00386a50d4602cc8fe800902be002c334814d0a2602d20a6c0070d4a1a8c05991fd0012057c0058669016a001c35180090bae1a942ee864b01fa02cc8fe800b044e057c2f1808105da2a8c86a8244829730b42ee85d70c9633e46748cf70a86253205ac261016903f62f280090ce2001c059923706ee47f42eb86a30d9a1a9400283f10ab232bc525895e816b2a8c05a40b38012175c00386a3001600141f885e30ce215642af80b30662423407e88690926526459140fd801615642af80090ce202cc198908d0bae00141f885e3091e001c352855b0abe462400486a30bae1b3407e855d085217742eb864b0ab610ac21c8a3881fb001c289853c816b00142ac8caf19f22e544a08c468167002c003815f1fed02be00283f10ab2) (ReplayFast.packedGroup 6 0x49f490381cd1bda370414781ff02fe35d40c28d6101ee00346fb826f0e461c340c48d2f1be629f40c58de30122481c6e081cd051e37ec7d290dd1b6900360bf8189001a05740c580011be600ac02b88b924ea15f41f58d0d067a37a423989ef0f3601ac779837515c22bb46ef402b831237cc53e81851ac205fc6978ded013e028c21a841f09de352a006c44d0892027a000c08300fe06ac02680bf0002065c6ba400180ba011469780d10056000401a8df308d6080c3da85451bf237dc2438de9189210ec26484e5001a352a022c04d028e068c0158001040644fc6f9807b008a471a03dc0df090a120c6fc8de90a8600f421d80bc808b01341a3817d056e0db2015c00108d601341a38d0d011e00ac8cc8d8909621bf4394836d033223a46b0402b810601fc06c8d2f0b1e3434000846b009a080c0a390cb23c202642528df280030004026807b1a5e46646c48147040601fc0438df3030e00ac6c480451a1900ae05c802b084d061e221843b1bf60c146f4407b810601fc03d80d98356362203dcdf3249e3434101819b1ac20a245894001800201768cc8d88800303646ba8ded009a0d1c10181a30002343402e8d2f1be610d4589807b1ac101760a38df3004f10d40224001800201340a381a301b235d402e8ded009e080c03f924f017237cc6978643004e00d421a927d0a8a1c2c6fb86f51d3231242718a58800337e4026814701b235d46f6804f040637cc3da843501be0b7414687310e52000206cc0d902fe362206cc1970346013405fc34706d901ee0cc836c80bb01748cc82bc80bb37b4027804d04060174686803700f636240c28d61027a37cc06c84351e8a1b9c0bf87230e0e35d493e80f71a5e0c240c38de280f70174686846b009a080c0a38df31bda013c21a8099222a35d4383807b24aa0654697407b832a096202ec46b1bda013c02683470406121c6f98de9087600f405f8d89028e037c03d805d0dce36d412c86fb044a08648e38dc10afe0a3c0cf819b07ea07d205fcded009a06146b0813d014601740c48a7c8147062412c407b9bda0f7c01e843b009e0134101808300fe021c0a380df0a161b9c3a386fb26a237ec10f8dc1035e017412c91c7051e01ea02ec04f087600f410186e70f421d5c041808725024c0c02e943680f7013410182bb03de358419a81991bc50136101808300fe021c6ec8881044608ac6e08db51bf606bc8cc8d8900f60b0c6f980a31bda02fc235804d090e37a457183df07f61e743ca874f0f4244748d0828f238e0962026c57f1be6037c6da803b1b8201346fc87b5051a05240a08df71a9613bc571930d0aee16545aa40bf9be6037c11582c3044636d401d807f010e020c4408dc1009a080c05f8df90f6a0a340a481411bee352c2778de915c615dc53540bf840601fc8688d75017e04ec0a481411ac237dc9258d4a817f037c01d804d0dce1c1c93e82a8814737648cc8d891be6037c115807b0586088c6da803b00fe021c04188811b82013410182d51e8a1bc439b873d05ba028c8688d75017e497c27484c906bd02fe6fd8db51bd24adc12880be814737648cc8d891be60b541118db50076080c115807b058601fc04380831102370402680df1e8a1cdc16e8dfb0146121ca2742dd8b1237e2051cdd904560b0c1118db5007601fc04380831102370402691991b1237cc06f820305aa1bc439e853b060e0a342a28df71216028c1c48ef304a2197a16ac13b029205046b08df72492352a161c2d51bf501ee6ec91991b1208ac6fd8d0d00f606740cb8d611aea0b0c16ac4431be50b0e1018b131be502760ce8d6080f746646c48d0d044636d401d807f010e020c4408dc1035e08ac1018de300f634bc04e819b1ac10276101807f010e020c440822b044636d46e081af007646646c48d0d1bc601ec69780d71bf604ec04e8df71f4a1c8c04d81951ae9027609d812b1bc6343406b822b1bf601fc0438083110237041118203013a1fc4264890a813b36d401d804d09de37a421f8f450de21c8c39e809b256e35d404e804283e3066c697407b81ae37040268dfb011a0a74903870b0e9644bc0f8833f0af615fc6b0807b1bee05249e442bd853236220bdc21702f50ac61938db48553493c69742999bf21ed401a4295842202cc6da4291935626fc94789a8851310d421d8ded067a37a2143c0f121de0c34a03428393a6290c5118a09077228ea13bc0eb04ed0a061db896084ff024407887310e661c1c38e87290e260734409816300264394347841a81673aa40d98ee70b21026e07b833f025d0116046804901ae00dc022828c800b026c00280b284eb244413a427da12e0d248a982d31286211c48a86ed265d09ee1c0852284eb18642f9837f04660294167902b0ebe0f4c31f83d7041e110c0a3809884e339c437488e1169909b623c87e284d726744c9840904d626941c0826d105a42aca2f8f93105e1af480b8999134626544cf86010a4e12fc4738fab0af244f2136c99304d626941c088f5134d09ae4c88993134e0eac32a84090d1209ac36e89a31eda1864420883f0ed21dbc7388fcb12e6266c136898f06fa1e0483483430692425c3d38b431332058409582c5037e068c29b8e6f14f62a12136c9a7133a48bc1cb909513323fc42938ac1103909ae4c989a70756510c41f8e711f9625cc30890612592))))) (q (q (q (ReplayFast.packedGroup 6 0x210441f876f1ce20d0c1b090690b9a174411d85f7112e0c3c162887121863ae431b88928353218c0be88671f963d9c423819990c6061c1d2805711463cdc44b87d11e4e224a0bec1870172226c037806d00ae01c403983bb072a0e4c451826b10c6213c8de82c9045e4b742cc817d112d061e0c3806f00da146c0d593aa830f02e444d818710ce01bc036804700e201cc236889711e2228c1d5943b108620fc42387590fb239c4376806b109e42548de906902c24eaa0c3c06f00da06ac0b993aa8173061c0cc80b910c5061e43180b90352219a05cc187112e228c79b883f0dd243d442e8e7110861f6430c85ef00da007c2008381107a09ec4278f59111621d4116860d2092076473c859b01724d4c30541a9830e225c4518f37107e1ba487a885d0d6e4c549a382e7025e1b7c000419982e6219a0c3c863110a21c4451818711263d4c41f8e7110861edc43e83b91042215c43581c11052213c9698866830f015c3e8417d8fa2224a0b7c625080105962fe838f04d5058e58a85eb08b5056e30d93d4828f0b244c4412f859a09aa092c3ad04d5041e1c089c081f722bc0a640d98be212a4063c247218903162828e4e817f14cc4f380bd87160e044d540a58c36115c251849e814717c430e82cd11a1027e3c188430cc102762f9823306fe1204052409989d2121c2dc409785ce0002042c8bb1a320d8a035c619075609d478b405da4ce076a026c4490a2d011621a8aea802f0f7c01e804f042201a43cf93510952005a015c701008a1c8401540458e021c541a482d8801b161c8824001800237dc0068d891be600ee2a28034800300346c480451ac204ec01d8d2f006a1ed46fc8195033e35d46f180f7009a1c7c09783f50002343404783c3074e0b5c1cd80850e59000601d8d2f001a36246f9819f008a35840ca8d7501ee04ec026871f025e0fd40af8de30136370414480df0096000407187d7117221e42268dfb1bd200f414a86f0809b00ec697800d1b12067c000874700ba056403580e30fae22e422684511bda37a46fd83df009a0f0a035c05d1f2e00ec697800d1b1237cc0ca84ef10e501763958713008a358401d8d2f001a36240ca8d7501ee352c16c830700ba3434047816480bb00346c4803b1a5e067c6f183c71bb2057c00081070fad013604b80e3249e3ad423593511b6901160f8803b807635d40068d890a360a6201dc04d017a358407b800d1b1204ec0b080a3013e0114147809101a20124000806b0e5a1cbc390870d14a200ac062805d1bb20c9c18d83251b6a00ec04e8dc1257a0ef202ec00d00020d1c19c87a51b820ca40fc8db5006243bc2188419013101360268045001a362405e8d61013e0a3c0688001200e37642d8800d1b1204ec000872d0e5e1cac390873314a201740d48dc103f243740168db5024a43bc2838df680d702f4035404d801a362405180bd1ac2058407b813b074a027c022828f0122034402480011e3a16c438190c30e5a1cbc31487210e7e00ac026868f1bb201741a4834d1b8207e486e81ad1b6a071c01d90ef104e3edc372841915521d8422e84bd07e60f9205ec19d0147003404f81610182461c0d0409f808a02446a580f3013e358405187110e52058c0ce8662814700346c48d4b02824cf4183809f1ac2067400680010fda0db204fcd4b01e600346c4814100720584022809101a201240608c73025606841d2809f0e621ccc39b87070e3a1ca438980c514a200ac0b186290d1e09fc17a809d046e20ec3b8409f9a9603cc0068d890282024406881a9010a1cb40b2409d83ca07ac7a28019086210641ee8099884e37b2042c00d1b12352c0a087150e42488c99e8a51005613242828307069237dc6ec807b82be041c28b406b8b623582022c00d1b1220ac38480451ac21cac2d84045833a0114006836d01f64e8a022c045001a3624415870b0e2a352c0a0933d060e06742ba836c808b00346c4882b0e121cac0488045018209ac15c8dc1001a362441587090e561c2c39f809100d637640268325060e0c9c6ef8db5211e06746b080f706fe058a035cdc1018209ac15c800d1b1220ac3858721013a017619c802a809b055c0008358808b352c0798164805704ec851400d8312062c6978de3001a370415c829d04d5003600681851ac205fc6ba80f70316378c0c48d2f0096000402a802b009a00c40d6824d010a06e40d98f77057e36d4217803b1bda13d46fb815d008a02246f9896907de09a2026c02b051e01540c28d6102fe35d407b818b1bc606246978001009a01746fb815d12d249d479e84c91a1a257438587150e420c246ec869d1dce0d64063830705d22be40a685691a95017600681851ac213d46f68001006a141c282813f03160624015828f1a5e05fc6ba804b03fa0c2c93784c71bf6092c9308df31a1a29f401b895d0e161c5495292bb21a637641088d4b02b60ac492b404d80560a3c00681851ac205fc6ba81891a5e062c0258001086201346fb84f51bda112c2238df31bf637a453e803d039a1c2c95292bb1bb208444978db514ba0afa026c189000205fc6ba8d2f089a11246f98de91bda0f7c9398570805700040fc817f031609340154045812211346f98de924fa0f7c7cf402b831605bc6f1400d82fe35d40c48d2f012206146b080f70316378c0068df704de1c8c3868df314fa) (ReplayFast.packedGroup 6 0x1ac41f816880d706d403580970d0e01b4055824e82d301ac04b8ff3036a1a1c03689c4815701ac37490170cb60e343aa88d9105e1ffc87a81b5012e1a1c03685f3059e18644218841108e1f643e486ed1eaa218405581691eea0f6a0b4c2cf0be606d4035838d012e1a1c03687550dd243d43ff882f11b2211c376861910861f647aa8861015621043e490170cb613fa055c1ad00be084410b826504c60f6c11a8475015605a42c441ad888606b41ed83530eee1de43bd873d1e8a1444a2582630462072a036c38d059e18641d78f3524a21c3c1128843108220fc32e8217069e0f5c3ac87d90ede1ba41a288d900da3d5204bc06b071a06d4167861910f621dc04b8f5513920ebc79a870f044a20fc10b834f07ae1ba4036c1ad0ffd01ae035806d012f08ac406406d806a01ac2f982cf02b627fa035c035282e20fc73888430fb21d8c3ac85f3059e1a1c01284a70496025c135806b077605cc0368a9f273a2822035c86f00d6276204bc0350952129c2f982cf04a21864318828f076208bc7b0809721961b7c133837b1fe22a7a125c7891cc23cdc125824f9fe62712125c7890457398405242258c321e2c3c486e91cc2519480b41b58be60b3c305880d1cc23cdc0da8ff3139106d62f982cf0c1620347308f37138906b606f8ad482cb289409bc1371442277411289dd144604dc51081ad02ca0e041d58a1b038209ac313823704c23d742fa882d143a42ac2068a0c82cb04dc51081ad0c0a288c4ee8981070e059431684010c3e287c2d987f70c9e0a9c0da41ad944627bc0d68a1d13ba20f44e441ad826e28844ee822b075610044c0824b143e1a140d688d31365092e2d689c9209224ac4d9422b8c4a27fa09bc61913ba04dc1158247144626043cb89c8826f18644ee89b303a20bcc1d5837d04fa2722039c073026d089612583ab0c060c6436e87a308da260412f8a1f0aa6089411985ff13fd092e1ad89b3049609ac36e842503f60e62125c0af1449091ea178a1b13ba08ac51184f7130218644e486ff123620f4a1489ef143a39e4506422b93ba186450d80a5026e20fc4e487d900e639c41358fcb059a26049e99095044b14e44f741d193662724052884303a2288c039826b0fb2186416681eb212e4f4c4c0837b13de18448b441d1814a45cc41f41379086029679b89c880e704dc03980a513dd04de3ec89c903a204dc4c0822b13fd04de7b18a1f0f72078c3ec87b70c3227fc25393eb0b8204dc2e485c70bda0b1441f849f143a39c406082b9074a0eec4ee8f59123a0dec9cf89b283a3272450f86850aa61acc2cd859d143a3ff477f80a51e6e27bc41f88471ede101c73886ed141a08944c0904903a226cca0a84b70a72022473f422b8c32129c7aa40738c1e186431784630a72053c039822d049205844ee8823139108963ec875910f601ac96e89dd136608661c992e6814b1f6430c84a91eaa029431789ff0d2211ba052c9810c221f6425485f10f6e1eb41478619143e4fa450e89ff08ae02942578b10829314b425485f10c321f74406882d0a8e152c31f8639200611140a480dd042a41920ffc0f513a907f63ec815b141507d620b8590808f011c69c85431a4107c62618303029907be30c8975212e25da0f5c6890ccd079625386852269077625088211d1a151a04bc631059e025a0edc369287d06be0d789b083b3438c912822518924d120e3c7d90f5a17c423f863f014e0b1482d41b98f9214320dbc4af1fb506be40a89da802b17bc1c083a9002a0b340d7878b101e0f5c2a19362835f0e0413841ad8cf617ec3c340af85e60df405741ab8c5e4c1a07dc2f506c1001600280fa810b001404241a9800a1e3a0ccc005036d028600280a0830f00145ae417d800a24a208dc0050235050e0029274824700145484121800a22ea05cc005116d022600288b480e700144594071800a22ba037c005115901b600288a880af00144534055800a093a029c005111d00ce002803280a3001404440478a8214fc68f4043800a2292013c463029d009630c8b00804717b49f440219d1e1b4a00fc627053e0f2c49c400591e2014c05c889b084a225c00f886300a6061c05c889b00de01b402b807100e600944518f370c3221043b78021237a00146cd900911261f3442b8023058a425c1be83bb10cd008e442802300a62a9c24640058c2201b40388005077a0bac78d4005847e0a1414582b5000900860298023003e02e444d806f00420bf491781228047007c43180530172226c037805700aa01c41ac92c9084a1a5c45186a1112e221482485971e6e222c44988430bda16743ec93eb10e1007e02980b9113601b400f802300e2213c75580271d42077421282ed0085009e02980b91136109443188a30d1201b400f8eab109e014c0c383a500ae0154023805100e2225c1768f37059e17cc30c92dd108620fc423833310ba1d643ec8e710dda166c035863f040204841a386a30d2e0f642cb8885112606942a285a31bd634b40138d08824302e444d806f0042008c03882fd0656048c0ee92a30c1213a474240258172226c212889700da007c012807100e61b4495190f10c1e213c75582ed10d61044279405382fa219c1bd8187074a02e444d806f00da0154010805100a601c4039886305ea06a44278397237a04841ac83490286228c1de81990d12)) (q (ReplayFast.packedGroup 6 0x3cc6508be701261fec3708091014706045d340938d4a32a403280630aa615442d34085810a461c5f34085827e32843518cac80e704fc1fe8ca109ce324a020c5570aa250243f58307039630d2016c1bf0a3900a6312849e804b065c2f3400b804a002c03688450dd620fc3748029000a02a47c48a231f7200d2014c025000a02a450b806d10861f64016802880170014055800b015100b601280a908ae186c0558843107e1edc3ec86e9093a052c7c484170b36134c2d4400b8c3617c45218a190cf23c3c7c4800b0a5e47c451b88350b3626343d693b12321009600280a90c3602ac01680250a06010401a852d0042195c41b40418d62115c30d85f1145e116451281dd010a20dc2a388df147a105c32c87e30b361a4480585d30f6e1f640204025805a001405480ab004a1164517808500e62892042c4570c3617c424e81630f661ec42cd87ab0dd2203439d847f0e9a1afc31f83f1146e09748c8898c80e728bc20b841d147a01cc41a874d201228da039c6910c3617c431887d90c72166c2784025805a132405480ab00e600d42f88687004a3fcc42187d90296085422b861b0f6e127c069849d0832013c3d688cd107e1ba429680210e9a1cec284856a80e700b443d8877143602947308148805b02ac0548005005a290c35984570c3617c45118687282e51d40128843107e28ec3db87d90d2211bc25f849f0bbe18bc292826b1d220a6c0cb8cb7100d00b652186310dbe149c01a86b319ce274c79b802d108500a67a0826a801717c405b8f88800b02a404980350c3602ac2f8800500d601b442188410f6e1f643b78fdb22763d048af815b0182105c135859b058a01cc343841328ea134c2d48987212a502c4dc89e311fa058473785df277a078ca3889ce800b02a401a861b015617c451280050f6e1f6489d88211e8218e420b8a3d09da09aa002c0050146002c04986cb015602a401a8a25005228643688085120a131419e80a719b2337406240858f961e0c50c84bf144a02a41bd80ab0a061a7c34a86a303d2144c0b383ed010a26fc06c8a3d083a1a2c7038d530a020d2415540d98b22402c2ef826b25f603644f440c5944a2414262833d014e392420e8a3d0d22461c0b381551ade0bbc18f84fb09f21be44df8fdf0cfe158451b40a7944a15046d284f5230e356a051c093015602a401a8a250052286466f8ce3005a1f8c2a38503120a131419e8e4b09ea461c6b8402d88ae186c2f887ad0f6e1f642e9847f1fb6094c0ad402988ae186c29487c51f7209b451b40058016024c8cc91030da21b2c01a80ab031605fc0c48185005239bc1f580050d2a1a5c34984eb13aa29b48a880b31dfd001688180291cde12fc8cc800502fa059c09080ff12ae13144ea8a6d22c60c2c0f883988053289450c89690a520312002d10308d600c40168005143244844b4840f0a52244a002c029006212fc0b380050376255c53689d4812700d4293800b0152115c30d80ab0be2028c049806b00da210c3d687b7036e11fa049c26b006a149c30d85f1113a029c3d487ad0f5e3a4c3d887e3102e3f6c89d854b120218e40ad80d1034a263410a83cf079243dc11f870b1056030c049836513d20eec1ca8f4a814f149c2f892a702d2029c51b41698be2149c95383f1006a3ff44a2859b147a1fd451240a38a4e02a405585f11e82203c40687ab1cc24a9c03683f1014e28dc0518ffc814f0fdc29b8a18814702a47a0880d1cc201b42938035014602ac0b480a719d61b1c3508c9f079a320a0b4c5510aa628dc2d78a3c814f02a47a0880d1cc201b42f8852708ae02ac40787ab08fe029c4088ef9001616dc40289e9045a08bc4c685370a32418c1ca828b285e00fc10285af03b10106748826a8017002c36486c30c1218442ea80a908ae186c05585f108d633ac6738e2300820b3ca0c8001101e4c3c40382571a29010630d898d00da210c3db87d9093a4f4420b859b0b222b7a005c611015202ac0b480410d8a00d430885d50be218c40d681990142059434f86a300160a4c39a815b074a0b9c156880d260e39843d88673104228f20d6c6c5006a17c405085030d4615340059312808311ac31885d92206466483a941f2516062c25f9019008204bc0c48d2682d311ac30486110bb205a483a831d07d24a2a0b4c03508d602ac72985290d9e182430885db0bb2175405484570be2073c6d481a5035a065c0b4891f0cd6070c6ab41ad99d6339c30d86311c6e2cd41e4815b1be6203c173930f0452201c14792ff1a2a34f46de8255095d05a60cf819d032e34f46b98d79123e02441558a1912fe4b7475140a9941605a450480ab0be21864035806d12fa210c42086110fb21dbc9b1863904d6166c0548a050c5e25ac98389c508aa078ca3889af212a0e5c29381c6815302ac2f8861902d2282403688430fb218e42cd863f058a4d8c13587ad00d625f430893e914063a141f881ad072a27641d58169141201ac4be80ab00da210c3d685f10fb24d8c13586190c7e0b1431c859b0c224fa45018e8507e206b41ca89d906f641244d785a105a60b4442386ed107e39c4437886d123a174411d8b1101521c0437a8a0106a206941ea41ad8c221b4482d8527068105a64ff85f1141602ac3438025140214b445883cf11b902ae2358a9e812f43d44168e6100db186437f86d280d7) (ReplayFast.packedGroup 6 0x83c0178db880a303dc02580df2249011611080bb258209cc3168176805f38041048213042e372c6ef8e2b03c200bc022404f81be388a024d2551a65011695a90e703c20bfc08e832c807709e42b783008013273c4ea89770c3e002200cc21501ba1ef2007c00f1926154c01d8ca1003200e44468bc909ce1a440e14019803201840278c1b193601062a180348033326c0248be7180203dc00c8ba7012201a200cc04f183601245f38c011936037c0078c930032022c0478b8501c601442a18f9100b2326c0278c1b0082037c0078c9300763284226804917ce012c022820300ca1f5c63191c702be0acc157833680a3003c02d8c92803301245f380f70096155c2aa80190e5e014202dd2631949014602488e917cd013e0078c93007632842268c9b00922f9c02580410aae15540ae817f180203dc0278b85006e036c04786e30dc21c4437e805f174e0394028820300b61bc45e4843524b2434c3328c9680bf01245f380f700d1016e2aa855700922f9c0bf8c0101ee013c5c280370096023c37187491936036c0078c9300763284226804100fe080c378805b088632a2027c03b194205740078c93089a03a40a1804f1792139c09492af03ae070c08d914c809f01245f3817f180203dc020803900be132408a804f0e21017e0078c93007632842268968807700ec60d8c9b001e324c0248be7009601042ab855500be2f240378a7509d202648908c01170a03bc01b808f0dc61c7c031813080df326c652853f006901a606a800f192601245f3804b00e601ba02fc00f192601245f3805f00d101be2ab855528dd01a60248be701e200e4220800f1926012c2ab855510261c7c39386e30f7e022c042853f194a49945c2808d011e2e9c0ca8c0080c7003c649804917ce017e27a8058807700ec64d400f8aaa1544007805f194210f403183fb07fa2f2423584c9193611cc5c285b90076306a030c51b1949017e64d800f007a01245f3804b008215542a9855108760fec2398b8500be31dc87c8c1b01be32b434f8ca9042e042a02fc5550aa2003c21d83fb08e62e1402f90f91835017e02f80df02be15542a8800f08760fec2398b85007a01245f3804b0082154c2cd810b0406082c10a8211189a318c61a80eb117202ca007c0a3001d016e0248be70aae154c0ac8123043e31dc0f98c4c801f024c60d805b007a1e7c0078ca100922f9c025804100d201840328c6280c301245f3804b00821e7c01e80690406003c650806f179205643a38c9b00c22e9c49f8451195222f41088c4d186a0abc86e4061801e32840378bc902b21e6438087950f4200f403c8c9700c203ac5c2808d24b501e62aa8553014901be01e879f0126306c0078ca10f2a1c743d0804917ce012c02085570aaa154c07886e1013601a403d8065174e318c0468b8501d601e463b806f1936112464b80a58936108203cc04917ce083c1048079186a31342988c8e8137024c02d8c1a80f701245f3923f0e36012c020806900ca318c04d8c8f0326300416c9223060e0d2c264807b18ed026e073804917ce48fc0788309067e31dc62682af10f24374654821118690196109821518ee017e3528ca8801f024c60d879f0e3601245f3800f179203c426a92d4801f154c0248be70f2a1e840538c97007a1e7c0498c1b0136300438e87070f3a1e4c3a1804b0082029403e815718ee0194654805f00d2083c1048213186a313463181b30b1624dc401828f055e323c5d38309001e030a053c4f50845017e2ab855100be037406b8c63170a4a5439c8251039230d2052c03d0f2a1e7c0498c1b013602940538ca501261e7c01e8c1b0f2a026c28d8c00814f140c1f88527201d029686a8c0081371c740248be7009601042ab855514a203dc27a86e1192e022c048808f174e2e1407180cb033e323c04d8c4d055e3b5c6318ca901ba085403440618f3e1e740248be7009601042a98551089222e4101806901aa03845d38c63158a018465440a38876326a049c03d0f2a013e0248be70096155c2aa817f031230045d380f7012501260c2804f192600f42ab85551836461c5e4819b033a06445d38c8f18020124068809101e6132c371870907520732027c04f18c6061460d819d0792323a049c0910dc10216020850e809f061460d8c9b009e00ec65040738936016619e8c96809f013c63b8c9b02a6113402c8ca9020a04d202cc1530082155c2aa82170886016461a822100a224fc0758ba7170a012401b9115011a033c3704059842e06448c38c0117920d74039404f993615542a98151044e021408d81110ea632a42268c97009e306c0bc8c010ae2028a027c0591942326c2a280df009e089c0888431008215542a9803901262e140cd8ba70936108425987a10c621b9c10892c11869024e6508c9b0a8a024c0cd8ba68127126c4ad40859936039c5d38093010a3282049c1510aaa154c0c88c01026a15c40178c9722565092042c0ed183603340a88c9b0a8a461c5e48ff7060e06448c58c0080c710f403140738aae154418681ca80cb154c2a88217088a169a031c5550aa213541fe405b81be326a020c041183604ec5f3814100b3461c5e4404180ca018c2aa855100b205e45f38139027a2f2463b91f7008213243a2879f00e5016602c8c77027a06145f340599802016c02c85570aaa02145e481450272))) (q (q (ReplayFast.packedGroup 6 0x118c25f8535251605cc4f2804101420dec024d3a713a1010678e817313ca28845038a41016a39ec0178041147e1e5c4e840458bf22d22020cef3062e1a540b3403d838a374a01dc3b505ea1a24484403180da3bf489c402f806226f401d89ad001626ec2368537005d00ee01a8031137a14e4231860f137e26bc31286d108da0dec4dd806d094e01ac421883f12ea1edc738940b135626a47ee8f5904d617444b5849d137210744d94031936600c44d789bf006a3fcc421883f0f5a1ba401d89ad0bf614b43a693ef169e26da01dc031007619e433b89b1081a26da01dc9bf135e00d47f988450dd621043e488430ec61a1c01886250d6600ec2e485c30bea17f44db8975038209ac20689b11d0e12e474b8f31103e126c4d4833b054900ee4df89af006a3fcc41f86e90c4a44cc96889b1228602f2018c9bb001626b44df8035006200f44db8677228600ec4d8403d807a26c425f85351e3a3eac8bf913c807b26fc33c803b8a5622fc2a74031935e26ec01a84a7137e002c4d685ef135600ec14b803d136e01041358ebf13723d4c0f28031107d01062f789bf287e0edc41f841500631ba42cd9133006100f64d589af137e002c4d685ef27da26e475f826b287e20fc374913313623c740b08290807726fc2f78625071e09ac01d89b91d7e25d43cb89a8807726fc2f786250d0a4fb40f2917d136e166c33c803080731adc36f839d017a003201bc533001900c67b789b0805f1e8c4dc89b1006a26cc282868b137e187c36988410f9214344d7402b93f2002c51f401985ce000400bc26b025e051a009c1971cdd003e00589ac801b005c00c8e01006a003c713800d0a0a3fac0098d3300b235ac0188d4f01e224cc000817f031609bc6bb8e150e46024414d9388803300c4007800d26e200d471385051c4611047f580591ad6353c0788039068e00bc099818b1c29003602c8d6b0062353c0788139022a003c71380591ad6006427a8e1d1c4611040188d4f027200e402587171e8a00ac70082870412084c10b8db91b96377c71581b30b1624dc006803b1cb20a9c0a7402b80b235ac02580311a9e00e409c800f1c4e388c22087171e8a006427a8e1d006a3fac4998001042a081c02d4019801e389c02c8d6b0062353c07880190e221c74137401980b235ac01890e51a9d004e01a800f03123faa007c00f02fe00dc007c013001e01646b580311a9e35dc00c8d9924460aac38887290b6234cc0cf81251c2900660078e231aee01646b580311a9e03c409c811505561c4438387290312062c6998e15012200641d9839a803303540e64013851e003c0188d4f00b235ac00980670056366401e82ab069a38043528e2b0032082c49e8dde807b00ac6cc800f0062353c699803d1aee065c6cc800f0062353c02c8d6b1c2a0f0c37b86a51c5608446dc873910a2344201ec96d244500ae00b800f00b235ac0188d4f01e204e43778d3302fe35dc0e6870b0e2a045200bc0411c45004e009802b001e01646b580311a9e03c409c804b002e4442015ce2301aa00f200bce23086a10ec70e833d1c31004e0078e230062353c02c8d6b1b32037c0098e290a86489a009ce231b32037c00780591ad600c46a780f100964fd421a8443087638747158e1909c64332007ce230a0601646b580311a9e00ac0438431089a11242288e191c3a135c26684d9008a204c91f84fb0082004c0d180591ad632c400780350316152470a8fe10fc1004e6cc8e2b1c3a386471180591ad600c46a781390072012c658800f0026372c0598db90422005c16f4013827200e4025820b117a0b7c38980172036004a022ce2b1c4601646b580311a9e04e401c871f0e461c4c0208a5b054605ec6e58db91c0206cc009830700b9010606f80d51b3200f60c48d32805713244b484c9005635dc01bce231b3200d42a1851b1c5100ae6cc8e2300560104714402b9b3200c46a78e2300b235ac01e8d11006a242c70083c7005600dc70a88f3033e1284024403d8062353c02c8d6b0afa3124485803d20e61e9418386d5008a09da01ec0591ad6366470083c71c2a0ce46e587a5055a3a9c10d82e50fa216342c58916806f1c2c38a872105b20d2491f40319c4600f402c8d6b009a35dc02780cd01da039407480011a66344401b80511c4e04fc220805f0936387419e8e1900621c7c3918f970e1a0ffc8a282c7039900c60268d77009e033401e80ed0002039469980e91a2200dc0288e270882017c040849b1c3a109c01880591ad601fc07b826f00c207348b3828f03f2372a030c03d009e03a4688804d1aee0334076800101ca34cc01b80511c4e110402f849b1c3a0cf470c84730102109c1ee870b0f320b2c282803480bf01646b580f7213e1c2c39092bb211608541038e1d00b738ac76b8dca80a301346bb803d009e0394074876d1a2234cc040896909de13242728e19063a432c24d894b1c3a0f74929404f830600f2026c17f007b00f402684e5009d01367148d99009a00d201ec03d009f3fac01a403d806a366401e8e29009b150c711403d9b32013c0ac80591ad604ec91b804d1aee387428b84ef0862114470c8e231c5600f400b8db900b6380410b83d1078e01445898ddf1c2a0ce46888277055a372a02dc18d0ec9006e0ba801b261501660c280351fd601640ce894e80b31a7412d402f9c02) (ReplayFast.packedGroup 6 0x5cc01280070c4a00143438035003a26244e883af119e210c42087b70ede003c017805d1686425c1a181a3002e04ac9be83bb034201c40608fdb13ed003e00e817306b608041c99043043241b47f8804303160b9c02781f70919001e002801d140d0016003800f13b2003c0028539004a502c035897c801f00147f8837b0a72009401a86871012210c3ec801d094e015c00780710726502c9be801703dd003e01a84a7004a1a1c40488430fb2015c0038979004600147f8837b0a72001c01280350d0e202442087c90c32425401789c113b6425c282850d059a003a011c035094e00147f88007004a1a1c40488430fb225bc00880290bda008c9b1800f93c63afc1354005800a001c0128035003a129c005805b13ae0e54a0587250a4e20740304007800e009401a801d00d2016c0138061106212642939095001d009e0058025000e016c01a8069094e0eac1ad8687101220fc73888430fb21edc30c8537245e00bc013805905e624740b092c30ba239bc0ad93eb0c6e12742ef859b03ea27d2034c007000b007400289ea800f00947f8837b000e01a40178027075605844838f1d13f901a603980070a7242544be4007800e3c740b08069004f009430c868711fa00ba003cff106f60d6c01280350d0e202441f8e7110861f641d58007004e00bc1cc81af05e6247413592c30ba23afc0ad86371425009e003853900e642540284007804a14e403983ab006a129c7f8837b0d0e202442386ed108a1bac41f8e7110821f2442187d90ec6007425c85050a1a3a5c24c89630a9a00bc0d390951096261c013826b002e42dc7ee800709be1702013c539212a009430c862f12ee4f1401340738a72183c04e8024803b0074012835b026e009401a801d14ae1e8c236842506f601dc03c853907561a1c36b883f1ce201ec25c84e1005e0e5c0398fcb138901ee0128035003a295c3d1842506f601dc4fe807987560d6c312809f0f6e04dc89d84130b5101de23685390f46295c00e8025075600d44f689ef0d0e14144f586d713ea06e44204069a45e004200ec603006a0094034801d04d605ac01792c708da295c29c807303d6270c4e389c508262722039c98112f625fc209897c80d301cc01a802513b2275c52b89db082604da012c035004a14dc505806913f6450c7798f1d1e723bd40088a2513d2058451b837b245e00bc36e8a41094e17b44cb80c71b5609ac3c18ebf1ec650e451e4069804a002c52b8a40804b282c50c806913f6002c520807713aa1e8c51e868d004a059203bc9d500d227ec0058a4100ee4b1c4c6407780d227ec0058a410c060074135816b045e0b2403489fb0016290401785990f4628f2034ca0b0c1e14e4231807314821b44253837b00d205cc1c9839525f64bcc4ea802f131a09ac1a480570f1a40d2034c9e900ee183c29c80730da20dec5208a19144a12e44508a0b113a265c4ea80690d1e26341cb802f0d020c841a4932080ef183c29c80730da229045128a1914160b3c166898d04d60e5c1ca8ebf005e27a449a8a3d0d021ad43e340738a7211b2038c53908c64bec7f8406f941628f420e8a2480d308cc1bf86b50c36129c1678f550be6203c40c8e710eaa4d5c376902b06c24be422b845d08be0f5c17c82f726aa12c202fca2100be2892033ca4113ca124450a406580824d1c4cb406385ea07b43118ef680971e144e640298c620e5c1ca802f0096278441f83ab1ce24314834891d0b92174404a82390c62012c420876f10861f643db80350c32280c253815b27d600a424e82d301861c2c4e6874b223a51c2030ca15001627b202fc06b130101761c4802e80b7002c02d40278c1e009a02dc9fb00d625ea02cc37b21e20a5a023caed008d015e30d8f5480ab1a842c84051802225fa002c005140d013e23b8034809b0134523804e809b01540898edb009a065c0284055809a01442da8055032e3b6a02ac2fb00ae01dc11e832a80a30bec1bb80550bc2044c11e942100ee0caa026c05105f601341bb85e10226508403b80f90655013602882fb009a215456390d500fa1fa41208645014202e476d405185f60cc4028805906ed014617d833100a23b6c02cc5e1284201da028c36f009f0bec799404d844e2392025c06d1465011e1cf800c808b00444fd4037873a00da020c26b03a60eb44ea40258972208420e850509f9006e3e087c31cc220cc809401180063c740b08173131a25e4008898926ba1014044820d04d64a3c4bb40118006263429a897d08c626047f988430fb23d8c78e817312f2065453180351e7226140b085ed28724fac0ad89870b360b14348816705de076c13584d31a4e0cf42454003808214d478e80350022000c00d9297039d006e29a892c80073c7429a84bf08c64a2c5318011125a000c32986a506d9004601a935d080a3c7423184bf0a6a298c945817302e205b40ca819101120cf4106826b004a24b4001801b00e20b0423686a307420a5c0084025925a000c01286410536011c36c401b8d2a006a020c5351e723c740b0804100963bd40279143008a28dc4f08927139901162f9804d0dfe1864028804513a5014630c8689277601144f3404f9dea01ac1c68a42809701048a1804b006901365218a3713aa27a433b82f506cd012e1bd85f31e3a058403589d513d20b3c3b581fd0f05010652080b51e3a)) (q (ReplayFast.packedGroup 6 0x1240058a41009200d429586790d7a20b4730944315ae3fcc568401582e6009a006c00b0019004e011800c8017000c1c5802f285e000c1bd8199071a000c1c5802f001625fc0b9801680170e344c08077071a000c1c5802f131a0dec34385050c2a12e43a8800b1312068c08780370099003e2f785ed0065002e295867900361372002c071008a01a2001c01f0026001400580590016011c0b2801d00061a44028800f0092015400a400f801e232c027400f8b36167482480328007002c01a80470026059400e80030092003c253804e801f0bd41d586870dae21043b788431ec6013c007859b0d5241241a38033127215442f6943903c60a8402881ab04d5003e20a88cb0bda014418a8032801700d40058003001d005613581fb0d26040a005c5ef0c620094009838100720054005803100da14b441f86e9105e27cc18a904913ea166c0f280208017002c4fd40158026005401d826a802b17bc1c0838f113a228400a403b80260094318805d02ca00ec75f8613132e012c037807f1c6214d4216404b8702040430a80ad0a4e05844128f1d0b5238c201dcebf1526118c1c0863100ba00342f783a514c60324000807f0c2a1df450985cb13f9003e4e8800f142a004c520883d123628cc4b789f6801f004c1c090ab105a3a4c73080130702290400786608053049ca5689f6804b007400fc00300b9002633d808a8007004c4cb804b00c6000c004810713aa273c4a3808f139a234c01740098096018c001801f04d6265c01a801305ea002449586891eda00bc41f88d30dd20094961882f295a07044f940258702004a004c035003e09ac02580630006002441a87b7141628f401281c113f5009601a882102c90026033882f215628dc50c81e711a6103475480291091000e4cb803500260094004803b0a5614b4003823301f63d9c4238f6d000601a201dc03b21522632031c01f04d616cc081801f04d616cc025862d00260094031898d13aa08cc2fe8fcb08c21e0c33b87591d0228da031c0250026018c4bb816f1389018e01a9433007619e429693c1000d012e00f826b0026011c02c804b00c6021c9e0805a80c7007c135804b00b2004c02380510c3e4e9c02d899700c6078c042946680c7007c1358059008e004c025861f274e016c16d862d278e067c9de404b803e09ac1bd80250c0e0b6c11f8285010e3aa40e08848803f265c00982370096011c02c86270d123cb417a8785108621043b1876f00c6007c3e78050809700d4009804b070200d47ee8f671072211c41790ab1e5a286451b840d13f601c457a404b8026041c4ea8261009602342fd882d138642ac20689c680ab004c140860700aa0e04006802911a6012c51b92d913a9012e1c0823704c2189c2fa804a80ab08dc02380590c4e1a247968785108621043b1876f1fae018c0284003800627ea009c03513d2276402a801313ae17ec039852d00f618943698843107e1eb437493ef0e9a0fc42b989e080f7279400589d70027004c039c68702c9004e4ec86250da6210c41f87d90dd2276403980550a6a12fc78e80111e72184c4f085f5105e0dec00989e527da056c4f182c50d22053408482010379004e1bd80730022118c25f8535036201ec1358013251602841d885130a2a368c0c383c280e701544ed80730cf202c40b2809113ae01f44bc904d105a4a244ec409193b6059405880550cf201cc3ef8fb913b101f602a89db0cf201cc0b284d10972141400d89e509b607041f8826b0ae6189c4f0810d1e2101ee78e837b00f605fc100807d02cd023e379883f070a19847ad8e68811b08dc1db86271eb9022e7c98e752156001a040c9d50102021e2d98102810302040e087f90ee61fcc3b382db147a1a340238245074a021c0f18ea91f8e4b7c044c391005d021e424884d06f60e440df88c9005d020616d862d147a1a345058621008e021c9e393bd249a4b341bd8391005e0bc40e0834913f617ec040408783c6160c042c59b0205020633d884d037e1aec189407f808e286433c84b903bd01f634a80a0808701ac02d4037808603f2002c005006d00ae002802a80f7001405f4079800a0a0a03bc005153501ce0028a9880e3001422c4069800a206a033c00528ad01860028a9480bf00141ba405d800a1b7a02dc0051315016600289d280af00145114055800a279a029c005142d01460028a3a809f00145044049800a28fa023c005148500ce0028a34805300141ce402780a609340d4837908ce11a41818032804b00145764023800a0e8a010c9eb0016281a00ec005008d005e17d852726fa0bec0b386910d064c5478e8035000a09ac14180170ffe20d44168f631cc2429c01f4017802e26044c689870d5e25f200bc9ef14be29145328a550772299a007ca4107562792003c05112f500160038005003a00d401281d1048e017a003c005003a2882002c01d004a00140038625001e005c4c489e506fe012200bc251000e001400e8035004a005c4dd922f212a285429c841313ed005e0128007006a00740028ff310861edc3d6800f13ca0eac312868705e60df405788fd2586019c13581610a6e3c74737891f13ee013c2ef8fdb22762084257841714722744745805509a60d243ae85410d3e3822007c025000e18940028687006a0074007839528161c947f88527142a013c2828020801f) (q (ReplayFast.packedGroup 5 0x184003805b1e92210c3b18fb703c6148400f80508013001c011802f001209ac0b9934880130014023800700b607ac02c4007800600140008047009e015c7f988410ede50bc014802f04d6016403c802d28e100160028035000e002c4ff86250dfe1b4c420883f0ede1ba400694af215627bc0088a0c800f0014003882d1cc23fcc08b40078016000c0b9800f006a00143438001295e20bc8558009000e00bc2fe90170ffe4d1c03286590a4e09aca318e67045e0b243ad845504ca39bc0df80271421003e00286870006000401480410dae210441f876f0dd2003601a8005000650bc017867b1f260004014826b00164504417800d138627cc3e683e713e900360018001005209aca17802f000a063c8a1801b138e1f3450940058006003417d8001285e263400287ff106a1d8c7b1817326fa0194505826b0c5200fc0168fb6801b0034017898d0cf6002c0008035001220cc3b4800f146e009c0df8dd2801f20cc3b4803c801b00bc0008a25006a003c51e802500360032007c0010006282c00b826b023e2752006c4170006000400b826b0016282c19e8629004228dc41788350f6e063c89d89fa800300740018001077609ac00c800f0026275400680f50111004e0078003003a00041dd80370031003e001801d00020eec00c826b008e01b416688430fb2004c02883e7009e003c0ad80348027000c023806d10821dbc0008059003a0eec00c826b02321f3401988c7005d00060018001008e015c00a85270056013c01880348003000c0098249000205cc02f4001801600040019025005e29fc04b88350fb2282c58a803480270004001801d04d6006403a9025005d0006001801d007600041358019204a00e2000c00126fa000a000c003003a0bec336859b1dd6020c4878ff7000218cc10e803b00260754121802f0bde025c87a82cd146e20d4135859d0fb24ba451e403b8b36000c00e8057008e010c343806b00da4094420802f0ede00ec780890f00b2020c1118ff7075e51c41a18dbb000204b416982cd0b4900ee00180470086090c7774031a28600c201cc02f012e07fa01bc09701120032018c83100a500b60f1801e802f020400b40198c620062015c631005500a647f8016804f079c00b40258fa2005a010c573002d007e3fb8016803b18c402e401b8c56005a009c5ab0025005e00b801d00362cda00ec0490016000c4e8801700362d2ca2183af28c620fc3ad86e9105e2d0400f801d152d007e0b9801700920eec9a38015155e149c820401d802e2cac024800b13a20ee45a283e7260200b4534401b8006012400589d122862904a21883f0dd201240148034802f) (ReplayFast.packedGroup 0 0x1800500b20014023800905f64df413583b10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32937 : (runProg 6 (evenMask 217) (s32937,get4 s32937 0) p32937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h91 h96 h104 h109 h111 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32937 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4852 u14 14) u78 78) u103 103) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1739,Z6253,Z1739,Z1739⟩,⟨(R u117 Z2780 117),(R Z7696 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z5208 u91 91),Z1119,Z1119⟩,⟨Z1950,(R Z6510 u104 104),Z1950,Z1950⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4342 u91 91) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5568 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),(R Z6787 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3375⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4759 u14 14) u78 78) u107 107),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1504 32),Z5982,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2634,Z7425,Z2634,Z2634⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4872 u14 14) u78 78) u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,Z6318,Z1788,Z1788⟩,⟨(R u53 Z2818 53),(R Z7755 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5312 u127 127),Z1153,Z1153⟩,⟨Z2032,Z6549,Z2032,Z2032⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z487 u78 78),Z4474,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,(R Z5691 u112 112),Z1322,Z1322⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6941,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3425⟩,⟨⟨(R u79 Z752 79),(R (R Z4779 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1551 u78 78),Z6050,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2672,Z7457,Z2672,Z2672⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4900 u14 14) u78 78) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6382,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2884 u64 64),(R Z7804 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨Z1180,(R Z5407 u127 127),Z1180,Z1180⟩,⟨(R u121 Z2117 121),(R Z6598 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3183⟩,⟨⟨(R u4 Z557 4),(R Z4602 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,Z5775,Z1363,Z1363⟩,⟨Z2467,Z7038,Z2467,Z2467⟩,Z3493⟩,⟨⟨Z873,(R (R (R Z4799 u14 14) u78 78) u91 91),Z873,Z873⟩,⟨(R u32 Z1608 32),Z6114,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2721 53),(R Z7577 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1095,(R Z5131 u112 112),Z1095,Z1095⟩,⟨(R u117 Z1903 117),Z6450,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z353 4),(R Z4270 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,(R (R Z5502 u91 91) u127 127),Z1221,Z1221⟩,⟨Z2166,(R Z6658 u104 104),Z2166,Z2166⟩,Z3317⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨Z1469,(R (R Z5849 u112 112) u127 127),Z1469,Z1469⟩,⟨Z2560,(R Z7237 u64 64),Z2560,Z2560⟩,Z3539⟩,⟨⟨Z915,(R (R Z4820 u14 14) u78 78),Z915,Z915⟩,⟨(R u1 Z1666 1),Z6182,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2745 117),Z7652,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4857 u14 14) u78 78) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1746,(R Z6270 u104 104),Z1746,Z1746⟩,⟨(R u117 Z2784 117),(R Z7718 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4027 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R Z5221 u91 91) u127 127),Z1126,Z1126⟩,⟨Z1970,Z6526,Z1970,Z1970⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z430 65),(R Z4362 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,(R Z5583 u127 127),Z1299,Z1299⟩,⟨Z2249,Z6824,Z2249,Z2249⟩,Z3384⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4764 u14 14) u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1511 32),Z5998,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2646,(R Z7433 u64 64),Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u103 103),Z6334,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2822 53),(R Z7765 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4130 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1157,(R Z5362 u127 127),Z1157,Z1157⟩,⟨Z2044,Z6561,Z2044,Z2044⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R Z492 u78 78),Z4494,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,(R (R Z5710 u103 103) u112 112),Z1331,Z1331⟩,⟨Z2359,Z6972,Z2359,Z2359⟩,Z3441⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4784 u14 14) u78 78) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),Z6062,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2691 u60 60),(R (R Z7478 u64 64) u104 104),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3911,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5072 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),Z6402,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2903,(R Z7818 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z321 79),(R Z4210 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1184 32),(R (R Z5422 u91 91) u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2136,Z6614,Z2136,Z2136⟩,Z3204⟩,⟨⟨(R u4 Z564 4),(R Z4650 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),Z5784,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7087,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3500⟩,⟨⟨Z887,(R (R (R (R Z4804 u14 14) u78 78) u91 91) u107 107),Z887,Z887⟩,⟨(R u32 Z1614 32),Z6129,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2725 53),Z7588,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4002 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,Z5153,Z1101,Z1101⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6466,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z371 68),Z4290,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1232 u96 96),Z5522,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2180,(R (R Z6670 u64 64) u104 104),Z2180,Z2180⟩,Z3331⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),Z4694,(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨Z1473,(R Z5862 u127 127),Z1473,Z1473⟩,⟨Z2581,Z7253,Z2581,Z2581⟩,Z3566⟩,⟨⟨Z926,(R (R (R Z4825 u14 14) u78 78) u127 127),Z926,Z926⟩,⟨(R u65 Z1694 65),Z6194,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7666 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R Z4862 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,(R Z6290 u64 64),Z1761,Z1761⟩,⟨(R u117 Z2788 117),Z7736,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4031 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,(R Z5263 u103 103),Z1130,Z1130⟩,⟨(R Z1974 u104 104),Z6534,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z456,Z4382,Z456,Z456⟩,⟨Z1309,(R Z5671 u127 127),Z1309,Z1309⟩,⟨(R Z2268 u60 60),(R Z6847 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3412⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1531,Z6014,Z1531,Z1531⟩,⟨Z2660,(R Z7443 u64 64),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R (R Z4889 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨Z2859,(R Z7781 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z258,(R Z4154 u107 107),Z258,Z258⟩,⟨Z1162,Z5380,Z1162,Z1162⟩,⟨Z2053,(R Z6567 u64 64),Z2053,Z2053⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z515 u15 15),(R Z4534 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1339 u122 122),(R (R Z5736 u103 103) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2370 u14 14) u45 45),Z6992,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3469⟩,⟨⟨(R u1 Z817 1),(R (R Z4789 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1562 32),(R Z6078 u104 104),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2696,(R Z7500 u64 64),Z2696,Z2696⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3981 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5086,Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6414,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2909 u104 104),(R (R Z7836 u64 64) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),Z4234,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R (R Z5460 u91 91) u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2149,Z6634,Z2149,Z2149⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u68 Z580 68),(R Z4656 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),(R (R Z5800 u107 107) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3517⟩,⟨⟨Z897,(R (R (R Z4809 u14 14) u78 78) u91 91),Z897,Z897⟩,⟨(R u32 Z1623 32),(R Z6146 u104 104),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2735 53),(R Z7611 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4008 u14 14) u78 78) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R (R Z5177 u112 112) u127 127),Z1105,Z1105⟩,⟨Z1935,Z6486,Z1935,Z1935⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z389 1),Z4298,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5532 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),(R Z6685 u64 64),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3351⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4732 u127 127),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R Z1495 u125 125),Z5923,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2602,(R Z7279 u104 104),Z2602,Z2602⟩,Z3577⟩,⟨⟨Z940,(R (R (R Z4842 u14 14) u78 78) u112 112),Z940,Z940⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u53 Z2756 53),(R Z7674 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4867 u14 14) u78 78) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,Z6306,Z1770,Z1770⟩,⟨(R u53 Z2808 53),(R Z7747 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4042 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1136,(R Z5276 u127 127),Z1136,Z1136⟩,⟨Z1981,Z6542,Z1981,Z1981⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z466 u14 14),Z4408,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1316,(R (R Z5679 u107 107) u127 127),Z1316,Z1316⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z6916 u64 64),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R (R Z4774 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6034,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2665,(R Z7452 u64 64),Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4894 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),Z6366,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2880 u64 64),Z7787,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4174,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,(R Z5399 u112 112),Z1176,Z1176⟩,⟨(R u57 Z2086 57),(R Z6578 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z548 4),Z4582,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R Z5769 u112 112),Z1349,Z1349⟩,⟨(R u109 Z2382 109),(R Z7022 u104 104),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3475⟩,⟨⟨(R u65 Z849 65),(R (R Z4794 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,(R Z6098 u64 64),Z1571,Z1571⟩,⟨(R u124 Z2707 124),(R Z7530 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3986 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,Z5105,Z1087,Z1087⟩,⟨(R u53 Z1877 53),Z6430,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z346 4),(R Z4254 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R Z5492 u91 91) u112 112),Z1211,Z1211⟩,⟨Z2156,(R Z6653 u104 104),Z2156,Z2156⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4670 u112 112) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5841 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7191,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨Z908,(R (R (R Z4815 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6166 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z7642 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4014 u14 14) u78 78) u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,Z5196,Z1115,Z1115⟩,⟨Z1945,Z6494,Z1945,Z1945⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z405 1),(R Z4314 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z5550 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2204,(R Z6710 u64 64),Z2204,Z2204⟩,Z3357⟩,⟨⟨(R u79 Z732 79),(R (R Z4754 u14 14) u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1499 u125 125),Z5966,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2611 u122 122),(R (R Z7387 u64 64) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3585⟩,⟨⟨(R Z964 u91 91),(R (R Z4847 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1734,Z6238,Z1734,Z1734⟩,⟨(R u53 Z2760 53),(R Z7684 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R (R Z4853 u14 14) u78 78) u103 103),Z970,Z970⟩,⟨Z1740,Z6254,Z1740,Z1740⟩,⟨(R u117 Z2781 117),(R Z7699 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R Z5215 u91 91) u112 112),Z1123,Z1123⟩,⟨Z1957,(R Z6511 u104 104),Z1957,Z1957⟩,Z2999⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5570 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,Z3376⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1505,Z5986,Z1505,Z1505⟩,⟨Z2635,(R Z7428 u104 104),Z2635,Z2635⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4874 u14 14) u78 78) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z6322,Z1789,Z1789⟩,⟨(R u53 Z2819 53),(R (R Z7758 u64 64) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R Z5326 u91 91) u127 127),Z1154,Z1154⟩,⟨Z2033,Z6550,Z2033,Z2033⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z488 u78 78),Z4475,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1325,(R (R Z5692 u112 112) u127 127),Z1325,Z1325⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6942,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3427⟩,⟨⟨Z758,(R (R Z4780 u14 14) u78 78),Z758,Z758⟩,⟨(R (R Z1552 u78 78) u96 96),Z6054,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2673,(R Z7460 u64 64),Z2673,Z2673⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4903 u14 14) u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6386,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2885 u64 64),(R Z7806 u104 104),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4194 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,(R Z5411 u127 127),Z1181,Z1181⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3198⟩,⟨⟨(R u4 Z560 4),(R Z4606 u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5778 u127 127),Z1364,Z1364⟩,⟨Z2469,Z7042,Z2469,Z2469⟩,Z3495⟩,⟨⟨Z877,(R (R (R Z4801 u14 14) u78 78) u91 91),Z877,Z877⟩,⟨(R u32 Z1609 32),Z6118,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2722 53),Z7578,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1097,Z5132,Z1097,Z1097⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6453,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z361 68),(R Z4272 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,(R Z5504 u91 91),Z1224,Z1224⟩,⟨Z2173,(R Z6659 u104 104),Z2173,Z2173⟩,Z3319⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4686,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1470,(R (R Z5852 u112 112) u127 127),Z1470,Z1470⟩,⟨Z2575,Z7238,Z2575,Z2575⟩,Z3540⟩,⟨⟨Z917,(R (R Z4821 u14 14) u78 78),Z917,Z917⟩,⟨(R u1 Z1668 1),Z6186,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2747 117),(R Z7659 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4858 u14 14) u78 78) u103 103) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1749,Z6274,Z1749,Z1749⟩,⟨(R u117 Z2785 117),(R (R Z7722 u64 64) u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,(R (R Z4028 u14 14) u78 78),Z175,Z175⟩,⟨Z1127,(R Z5234 u127 127),Z1127,Z1127⟩,⟨(R Z1971 u104 104),(R Z6529 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4366 u91 91) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,(R Z5586 u127 127),Z1300,Z1300⟩,⟨Z2264,Z6825,Z2264,Z2264⟩,Z3385⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4766 u14 14) u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1513 32),Z6002,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2649,Z7435,Z2649,Z2649⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1815 u107 107),Z6342,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2833 117),(R Z7768 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4134,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1158,(R Z5368 u103 103),Z1158,Z1158⟩,⟨Z2047,Z6562,Z2047,Z2047⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨(R Z1336 u122 122),(R Z5713 u103 103),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2360,(R Z6976 u104 104),Z2360,Z2360⟩,Z3443⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4785 u14 14) u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1557 32),Z6066,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2692 u60 60),Z7481,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3977 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5074,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),Z6406,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2906 u104 104),(R Z7819 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z330 u103 103),Z4214,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1186,(R Z5429 u91 91),Z1186,Z1186⟩,⟨Z2143,Z6622,Z2143,Z2143⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u4 Z566 4),(R Z4651 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R Z5785 u127 127),Z1396,Z1396⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7117 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3501⟩,⟨⟨Z888,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z888,Z888⟩,⟨(R u32 Z1617 32),Z6130,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2726 53),(R Z7596 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4004 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1102,(R Z5156 u127 127),Z1102,Z1102⟩,⟨Z1924,(R Z6470 u104 104),Z1924,Z1924⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z372 68),Z4292,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1233 u96 96),(R Z5525 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2183 u122 122),(R (R Z6671 u64 64) u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3337⟩,⟨⟨(R u79 Z637 79),Z4702,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1476,(R Z5865 u127 127),Z1476,Z1476⟩,⟨Z2582,(R Z7256 u64 64),Z2582,Z2582⟩,Z3568⟩,⟨⟨Z928,(R (R (R Z4838 u14 14) u78 78) u103 103),Z928,Z928⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z7668,Z2753,Z2753⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R Z4863 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1762,Z6294,Z1762,Z1762⟩,⟨(R u117 Z2789 117),Z7737,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4032 u14 14) u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1132,(R Z5264 u103 103),Z1132,Z1132⟩,⟨Z1975,Z6537,Z1975,Z1975⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z461 u14 14),Z4398,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1310,(R Z5674 u107 107),Z1310,Z1310⟩,⟨(R u124 Z2282 124),(R Z6862 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3413⟩,⟨⟨(R u79 Z745 79),(R (R Z4770 u14 14) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨Z2661,(R Z7447 u104 104),Z2661,Z2661⟩,Z3625⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z4890 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2866,(R Z7782 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z264,(R Z4162 u112 112),Z264,Z264⟩,⟨Z1163,(R Z5381 u127 127),Z1163,Z1163⟩,⟨Z2055,Z6570,Z2055,Z2055⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z517,(R (R Z4552 u103 103) u127 127),Z517,Z517⟩,⟨(R Z1340 u122 122),(R (R (R Z5737 u103 103) u112 112) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2374 u14 14),(R Z7000 u64 64),(R Z2374 u14 14),(R Z2374 u14 14)⟩,Z3470⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4790 u14 14) u78 78) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨(R u124 Z2697 124),Z7503,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3982 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z5087 u127 127),Z1079,Z1079⟩,⟨(R Z1865 u104 104),Z6418,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2910 u104 104),(R (R Z7839 u64 64) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z340 4),Z4238,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),(R (R Z5472 u91 91) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2150,Z6638,Z2150,Z2150⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z4659 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u60 60),(R (R (R Z5801 u107 107) u112 112) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7152 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨Z901,(R (R (R Z4811 u14 14) u78 78) u91 91),Z901,Z901⟩,⟨(R (R u32 Z1628 32) u64 64),Z6150,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2736 53),Z7634,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4010 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R Z5182 u127 127),Z1108,Z1108⟩,⟨Z1937,(R Z6489 u64 64),Z1937,Z1937⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5535 u103 103) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,(R Z6686 u64 64),Z2193,Z2193⟩,Z3352⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4751 u14 14) u78 78),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R Z1496 u125 125),Z5954,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2607 u122 122),(R (R Z7282 u64 64) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3579⟩,⟨⟨Z941,(R (R Z4843 u14 14) u78 78),Z941,Z941⟩,⟨Z1713,Z6218,Z1713,Z1713⟩,⟨(R u53 Z2757 53),(R (R Z7677 u64 64) u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z4869 u14 14) u78 78) u107 107) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1777,Z6309,Z1777,Z1777⟩,⟨(R u53 Z2809 53),Z7750,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4044 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5294 u112 112),Z1137,Z1137⟩,⟨Z1984,(R Z6545 u104 104),Z1984,Z1984⟩,(R u124 Z3087 124)⟩,⟨⟨Z470,Z4414,Z470,Z470⟩,⟨Z1317,(R Z5687 u112 112),Z1317,Z1317⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6934,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3420⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4775 u14 14) u78 78) u107 107),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1548 u96 96),Z6038,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2666,Z7454,Z2666,Z2666⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4896 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),Z6370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2881 u64 64),(R Z7796 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z277,Z4182,Z277,Z277⟩,⟨Z1177,(R Z5401 u112 112),Z1177,Z1177⟩,⟨(R u57 Z2091 57),Z6582,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4586 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1353,(R Z5770 u112 112),Z1353,Z1353⟩,⟨Z2391,(R Z7023 u104 104),Z2391,Z2391⟩,Z3488⟩,⟨⟨(R u65 Z851 65),(R (R Z4795 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1593 79),Z6102,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u124 Z2709 124),(R Z7538 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3987 u14 14) u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1088,(R Z5108 u112 112),Z1088,Z1088⟩,⟨(R u53 Z1881 53),Z6434,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z347 4),(R Z4256 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1212,Z1212⟩,⟨Z2157,(R Z6654 u104 104),Z2157,Z2157⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z589 68),(R (R Z4671 u112 112) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R (R Z5842 u112 112) u127 127),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7196 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨Z911,(R (R Z4816 u14 14) u78 78),Z911,Z911⟩,⟨(R (R u32 Z1632 32) u64 64),Z6170,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2741 117),Z7643,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4015 u14 14) u78 78) u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R Z5197 u103 103),Z1116,Z1116⟩,⟨Z1946,Z6498,Z1946,Z1946⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z415 65),(R Z4322 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5552 u107 107) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,Z6716,Z2209,Z2209⟩,Z3359⟩,⟨⟨(R u79 Z733 79),(R (R Z4756 u14 14) u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1500,Z5970,Z1500,Z1500⟩,⟨Z2613,Z7414,Z2613,Z2613⟩,Z3586⟩,⟨⟨Z966,(R (R (R Z4848 u14 14) u78 78) u127 127),Z966,Z966⟩,⟨Z1735,Z6242,Z1735,Z1735⟩,⟨(R u53 Z2761 53),(R Z7687 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4854 u14 14) u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1743,Z6262,Z1743,Z1743⟩,⟨(R u117 Z2782 117),(R Z7704 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R Z5216 u91 91),Z1124,Z1124⟩,⟨Z1959,Z6514,Z1959,Z1959⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z427 65),(R Z4350 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),(R (R Z5571 u112 112) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z6821,Z2243,Z2243⟩,Z3380⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4762 u14 14) u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1507,Z5989,Z1507,Z1507⟩,⟨Z2639,Z7429,Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z4875 u14 14) u78 78) u107 107) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,(R Z6326 u104 104),Z1790,Z1790⟩,⟨(R u53 Z2820 53),Z7759,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z225,Z4122,Z225,Z225⟩,⟨Z1155,Z5330,Z1155,Z1155⟩,⟨Z2035,Z6553,Z2035,Z2035⟩,(R u124 Z3098 124)⟩,⟨⟨Z490,(R Z4488 u112 112),Z490,Z490⟩,⟨Z1326,(R Z5701 u127 127),Z1326,Z1326⟩,⟨(R (R u109 Z2346 109) u125 125),Z6961,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3428⟩,⟨⟨(R u32 Z777 32),(R (R Z4782 u14 14) u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2678,(R Z7468 u104 104),Z2678,Z2678⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5061,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6394,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2892,(R (R Z7807 u64 64) u104 104),Z2892,Z2892⟩⟩,⟨⟨(R Z303 u15 15),Z4198,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,(R Z5414 u127 127),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6606 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3199⟩,⟨⟨(R u4 Z561 4),(R Z4614 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,Z5779,Z1367,Z1367⟩,⟨Z2472,Z7071,Z2472,Z2472⟩,Z3496⟩,⟨⟨Z882,(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),Z882,Z882⟩,⟨(R u32 Z1611 32),Z6122,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2723 53),(R Z7582 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3994 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,Z5133,Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z6454,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z365 68),Z4274,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R (R Z5508 u91 91) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2175,(R Z6666 u104 104),Z2175,Z2175⟩,Z3321⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4690 u127 127),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1471,(R Z5856 u127 127),Z1471,Z1471⟩,⟨Z2576,(R Z7242 u104 104),Z2576,Z2576⟩,Z3550⟩,⟨⟨Z922,(R (R Z4822 u14 14) u78 78),Z922,Z922⟩,⟨Z1680,Z6190,Z1680,Z1680⟩,⟨(R u117 Z2748 117),(R Z7661 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4859 u14 14) u78 78) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1755,Z6278,Z1755,Z1755⟩,⟨(R u117 Z2786 117),Z7734,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4029 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z5261 u103 103) u112 112),Z1128,Z1128⟩,⟨(R Z1972 u104 104),(R Z6530 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3014 57)⟩,⟨⟨Z436,(R (R Z4368 u91 91) u127 127),Z436,Z436⟩,⟨Z1302,(R Z5665 u112 112),Z1302,Z1302⟩,⟨(R Z2266 u60 60),(R Z6828 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3386⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1515 32),(R Z6006 u104 104),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2658,(R Z7438 u104 104),Z2658,Z2658⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1023,Z1023⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z6346 u64 64),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2836 117),(R Z7775 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z251,Z4142,Z251,Z251⟩,⟨Z1160,(R Z5375 u112 112),Z1160,Z1160⟩,⟨Z2050,(R Z6565 u64 64),Z2050,Z2050⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z503,(R (R Z4528 u103 103) u112 112),Z503,Z503⟩,⟨(R Z1337 u122 122),(R (R Z5732 u103 103) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2362,Z6977,Z2362,Z2362⟩,Z3445⟩,⟨⟨Z811,(R (R Z4787 u14 14) u78 78),Z811,Z811⟩,⟨(R u32 Z1558 32),Z6070,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2693,(R Z7482 u64 64),Z2693,Z2693⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3978 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5076,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z6409,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2907,(R Z7821 u104 104),Z2907,Z2907⟩⟩,⟨⟨Z334,(R Z4218 u107 107),Z334,Z334⟩,⟨(R u32 Z1191 32),(R (R Z5430 u91 91) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,(R Z6626 u64 64),Z2145,Z2145⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u68 Z574 68),(R Z4652 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1399 32),(R Z5788 u127 127),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7120,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3503⟩,⟨⟨Z890,(R (R (R Z4807 u14 14) u78 78) u91 91),Z890,Z890⟩,⟨(R u32 Z1618 32),Z6138,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2729 53),(R Z7599 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4005 u14 14) u78 78) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R Z5174 u112 112),Z1103,Z1103⟩,⟨Z1928,Z6474,Z1928,Z1928⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z377 68),Z4294,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1234 u96 96),Z5528,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2185 u122 122),Z6674,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3339⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z4708 u127 127),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1479,(R Z5868 u127 127),Z1479,Z1479⟩,⟨Z2585,(R Z7259 u104 104),Z2585,Z2585⟩,Z3570⟩,⟨⟨Z935,(R (R Z4839 u14 14) u78 78),Z935,Z935⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),(R Z7672 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R Z4864 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1763,Z6298,Z1763,Z1763⟩,⟨Z2805,(R Z7740 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4034 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1134,(R Z5266 u103 103),Z1134,Z1134⟩,⟨(R Z1976 u104 104),Z6538,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z462 u14 14),Z4402,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1311,(R Z5675 u107 107),Z1311,Z1311⟩,⟨(R u124 Z2284 124),(R (R Z6873 u64 64) u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3415⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4772 u14 14) u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1535,(R Z6026 u64 64),Z1535,Z1535⟩,⟨Z2662,Z7448,Z2662,Z2662⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u53 Z1033 53),(R (R Z4892 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1825 4),Z6361,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2871,(R Z7783 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z270,Z4166,Z270,Z270⟩,⟨Z1164,(R Z5397 u112 112),Z1164,Z1164⟩,⟨Z2056,Z6574,Z2056,Z2056⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4566,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1346,(R (R Z5746 u103 103) u127 127),Z1346,Z1346⟩,⟨(R u109 Z2379 109),Z7005,(R u109 Z2379 109),(R u109 Z2379 109)⟩,Z3471⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨(R u124 Z2703 124),(R Z7511 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3983 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z5090 u91 91),Z1082,Z1082⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R Z2911 u104 104),(R Z7845 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4250 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,(R (R Z5476 u91 91) u107 107),Z1205,Z1205⟩,⟨Z2151,Z6646,Z2151,Z2151⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z4660 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1435 124),(R Z5838 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7159 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3528⟩,⟨⟨Z903,(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),Z903,Z903⟩,⟨(R (R u32 Z1629 32) u64 64),Z6154,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7637 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4012 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R Z5186 u127 127),Z1113,Z1113⟩,⟨Z1939,(R Z6490 u64 64),Z1939,Z1939⟩,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z396 1),(R Z4310 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5538 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6694,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u109 Z644 109),(R (R Z4752 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1497 u125 125),Z5958,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2608 u122 122),(R Z7342 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3581⟩,⟨⟨Z942,(R (R Z4844 u14 14) u78 78),Z942,Z942⟩,⟨Z1726,Z6226,Z1726,Z1726⟩,⟨(R u53 Z2758 53),Z7678,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4870 u14 14) u78 78) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,Z6310,Z1782,Z1782⟩,⟨(R u53 Z2810 53),(R Z7753 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z5297 u112 112) u127 127),Z1146,Z1146⟩,⟨(R Z1998 u47 47),(R Z6546 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u124 Z3088 124)⟩,⟨⟨Z476,(R Z4418 u127 127),Z476,Z476⟩,⟨Z1319,(R Z5688 u112 112),Z1319,Z1319⟩,⟨(R u109 Z2326 109),Z6937,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3422⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6042,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2667,(R Z7455 u104 104),Z2667,Z2667⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,(R (R (R Z4897 u14 14) u78 78) u127 127),Z1044,Z1044⟩,⟨(R u4 Z1833 4),Z6374,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2882,(R Z7797 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R Z279 u78 78),(R Z4186 u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,(R (R Z5402 u112 112) u127 127),Z1178,Z1178⟩,⟨(R u57 Z2097 57),Z6586,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4588 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1355,(R Z5772 u112 112),Z1355,Z1355⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z7026 u64 64) u104 104),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3489⟩,⟨⟨(R u65 Z854 65),(R (R Z4797 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6106,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u124 Z2710 124),(R (R Z7556 u64 64) u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3988 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z5114 u127 127),Z1090,Z1090⟩,⟨(R u53 Z1883 53),Z6442,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z351 4),Z4258,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1215,(R Z5495 u91 91),Z1215,Z1215⟩,⟨Z2159,(R Z6655 u104 104),Z2159,Z2159⟩,(R u124 Z3301 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z4672 u112 112) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,(R Z5845 u112 112),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7217,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨Z913,(R (R (R Z4817 u14 14) u78 78) u107 107),Z913,Z913⟩,⟨Z1659,Z6174,Z1659,Z1659⟩,⟨(R u117 Z2742 117),(R Z7646 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4016 u14 14) u78 78) u107 107),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R Z5199 u107 107),Z1117,Z1117⟩,⟨Z1947,Z6502,Z1947,Z1947⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z418 65),(R Z4330 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5566 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u47 47),(R Z6725 u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3372⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4757 u14 14) u78 78) u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1501 32),Z5974,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2622,Z7418,Z2622,Z2622⟩,Z3589⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4849 u14 14) u78 78) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1736,Z6246,Z1736,Z1736⟩,⟨(R u53 Z2762 53),Z7688,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4855 u14 14) u78 78) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,Z6266,Z1744,Z1744⟩,⟨(R u117 Z2783 117),(R Z7712 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4026 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z5220 u91 91),Z1125,Z1125⟩,⟨Z1968,Z6518,Z1968,Z1968⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z428 65),(R Z4354 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5576 u127 127),Z1288,Z1288⟩,⟨Z2247,(R Z6823 u104 104),Z2247,Z2247⟩,Z3382⟩,⟨⟨(R u79 Z739 79),(R (R Z4763 u14 14) u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1509,Z5990,Z1509,Z1509⟩,⟨Z2645,Z7430,Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6330,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2821 53),(R Z7762 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z4126,Z228,Z228⟩,⟨Z1156,(R Z5339 u127 127),Z1156,Z1156⟩,⟨Z2038,Z6554,Z2038,Z2038⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R Z491 u78 78),Z4490,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,Z5703,Z1328,Z1328⟩,⟨Z2348,(R Z6970 u64 64),Z2348,Z2348⟩,Z3430⟩,⟨⟨(R u32 Z778 32),(R (R (R Z4783 u14 14) u78 78) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1554 32),Z6061,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2690 u60 60),Z7469,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5066 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z6398 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2894,(R Z7814 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z310,Z4206,Z310,Z310⟩,⟨Z1183,(R Z5417 u127 127),Z1183,Z1183⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6610,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3200⟩,⟨⟨(R u4 Z563 4),(R (R Z4620 u107 107) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5782 u127 127),Z1394,Z1394⟩,⟨(R (R Z2475 u47 47) u64 64),Z7084,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3498⟩,⟨⟨Z885,(R (R (R Z4803 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨(R u32 Z1612 32),Z6126,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2724 53),(R Z7587 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3996 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,(R Z5137 u127 127),Z1100,Z1100⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6462,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z366 68),(R Z4286 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1230 u96 96),(R Z5521 u103 103),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2177,(R (R Z6669 u64 64) u104 104),Z2177,Z2177⟩,Z3323⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u45 45),(R Z4692 u127 127),(R (R (R Z622 u14 14) u15 15) u45 45),(R (R (R Z622 u14 14) u15 15) u45 45)⟩,⟨Z1472,(R Z5859 u127 127),Z1472,Z1472⟩,⟨Z2580,Z7248,Z2580,Z2580⟩,Z3564⟩,⟨⟨Z924,(R (R Z4824 u14 14) u78 78),Z924,Z924⟩,⟨(R u65 Z1689 65),Z6193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z7663,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1760,Z6286,Z1760,Z1760⟩,⟨(R u117 Z2787 117),(R Z7735 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4030 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5262 u103 103),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z6533,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3015 57)⟩,⟨⟨Z440,Z4374,Z440,Z440⟩,⟨Z1305,Z5668,Z1305,Z1305⟩,⟨(R Z2267 u60 60),Z6831,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3390⟩,⟨⟨(R u79 Z743 79),(R (R Z4768 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨Z2659,Z7439,Z2659,Z2659⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4888 u14 14) u78 78) u112 112) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6350,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2845 117),Z7778,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4150,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1161,Z5378,Z1161,Z1161⟩,⟨Z2052,(R Z6566 u64 64),Z2052,Z2052⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R Z514 u15 15),(R Z4530 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1338 u122 122),(R (R Z5734 u103 103) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2365,(R Z6981 u64 64),Z2365,Z2365⟩,Z3446⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1560 32),Z6074,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u124 Z2694 124),(R Z7485 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3980 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5082,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z6410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2908 u104 104),(R Z7833 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4230,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2147,(R Z6630 u104 104),Z2147,Z2147⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u68 Z577 68),(R Z4655 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1400 32),(R (R Z5797 u107 107) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2507,(R Z7136 u64 64),Z2507,Z2507⟩,Z3505⟩,⟨⟨Z895,(R (R (R Z4808 u14 14) u78 78) u91 91),Z895,Z895⟩,⟨(R u32 Z1620 32),Z6142,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2732 53),(R Z7604 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4007 u14 14) u78 78) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,(R Z5176 u112 112),Z1104,Z1104⟩,⟨Z1931,Z6478,Z1931,Z1931⟩,(R u121 Z2942 121)⟩,⟨⟨Z387,Z4296,Z387,Z387⟩,⟨Z1235,(R Z5531 u127 127),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z6682,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3341⟩,⟨⟨(R u79 Z639 79),Z4714,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1487,Z5895,Z1487,Z1487⟩,⟨Z2599,(R Z7278 u104 104),Z2599,Z2599⟩,Z3575⟩,⟨⟨Z938,(R (R (R Z4840 u14 14) u78 78) u107 107),Z938,Z938⟩,⟨Z1706,(R Z6210 u104 104),Z1706,Z1706⟩,⟨(R u53 Z2755 53),(R Z7673 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R Z4866 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨(R u53 Z2807 53),Z7744,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4036 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,Z5273,Z1135,Z1135⟩,⟨Z1978,Z6541,Z1978,Z1978⟩,(R u124 Z3085 124)⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨Z1315,(R Z5676 u107 107),Z1315,Z1315⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6880 u64 64),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3417⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4773 u14 14) u78 78) u103 103),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1544,Z6030,Z1544,Z1544⟩,⟨Z2663,Z7449,Z2663,Z2663⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4893 u14 14) u78 78) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z6362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2878,(R (R Z7786 u64 64) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z275 u78 78),Z4170,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1175,(R Z5398 u112 112),Z1175,Z1175⟩,⟨Z2083,(R Z6577 u104 104),Z2083,Z2083⟩,Z3158⟩,⟨⟨Z546,Z4574,Z546,Z546⟩,⟨Z1347,(R Z5757 u107 107),Z1347,Z1347⟩,⟨(R u109 Z2380 109),(R Z7021 u64 64),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3472⟩,⟨⟨(R u65 Z845 65),(R (R Z4793 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨Z2705,Z7514,Z2705,Z2705⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3984 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,(R Z5098 u91 91),Z1084,Z1084⟩,⟨(R u53 Z1874 53),(R Z6426 u104 104),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z345 4),(R Z4252 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,(R (R Z5477 u91 91) u107 107),Z1209,Z1209⟩,⟨Z2154,(R Z6650 u64 64),Z2154,Z2154⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z4669 u112 112) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1436 124),(R Z5839 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7162 u64 64) u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨Z905,(R (R Z4814 u14 14) u78 78),Z905,Z905⟩,⟨(R (R u32 Z1630 32) u64 64),Z6162,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2738 117),Z7638,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4013 u14 14) u78 78) u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5192 u127 127),Z1114,Z1114⟩,⟨Z1942,Z6493,Z1942,Z1942⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z398 1),(R Z4312 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5547,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2199,(R Z6698 u64 64),Z2199,Z2199⟩,Z3355⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1498 u125 125),Z5962,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2610 u122 122),(R Z7361 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3582⟩,⟨⟨Z956,(R (R Z4845 u14 14) u78 78),Z956,Z956⟩,⟨Z1729,Z6234,Z1729,Z1729⟩,⟨(R u53 Z2759 53),(R Z7681 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4871 u14 14) u78 78) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z6314,Z1787,Z1787⟩,⟨(R u53 Z2817 53),(R Z7754 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R Z5302 u127 127),Z1151,Z1151⟩,⟨(R Z2001 u47 47),(R Z6547 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u124 Z3095 124)⟩,⟨⟨Z482,(R Z4420 u127 127),Z482,Z482⟩,⟨Z1320,(R Z5689 u112 112),Z1320,Z1320⟩,⟨(R u111 (R u109 Z2332 109) 111),(R Z6940 u104 104),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3424⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4778 u14 14) u78 78),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6046,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2670,Z7456,Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4899 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z6378 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2883 u64 64),Z7801,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4188 u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,Z5404,Z1179,Z1179⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6594,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4596 u107 107) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,(R (R Z5773 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2465,Z7027,Z2465,Z2465⟩,Z3491⟩,⟨⟨Z864,(R (R (R Z4798 u14 14) u78 78) u127 127),Z864,Z864⟩,⟨(R u32 Z1607 32),Z6110,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2715,Z7568,Z2715,Z2715⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R Z5127 u103 103),Z1093,Z1093⟩,⟨(R u53 Z1887 53),(R Z6446 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z352 4),Z4266,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1218,(R (R Z5498 u91 91) u127 127),Z1218,Z1218⟩,⟨Z2164,(R Z6657 u104 104),Z2164,Z2164⟩,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1455,(R (R Z5846 u112 112) u127 127),Z1455,Z1455⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7221 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3538⟩,⟨⟨Z914,(R (R (R Z4819 u14 14) u78 78) u112 112),Z914,Z914⟩,⟨(R u1 Z1663 1),Z6178,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2744 117),(R Z7651 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z5207 u127 127),Z1118,Z1118⟩,⟨Z1948,Z6506,Z1948,Z1948⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4334 u91 91) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5567 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u47 47),(R Z6730 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3373⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4758 u14 14) u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1502 32),Z5978,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2623,Z7423,Z2623,Z2623⟩,Z3591⟩,⟨⟨(R Z968 u91 91),(R (R (R (R Z4850 u14 14) u78 78) u103 103) u107 107),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1738,Z6250,Z1738,Z1738⟩,⟨(R u53 Z2763 53),(R Z7691 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32937 ok32937)
