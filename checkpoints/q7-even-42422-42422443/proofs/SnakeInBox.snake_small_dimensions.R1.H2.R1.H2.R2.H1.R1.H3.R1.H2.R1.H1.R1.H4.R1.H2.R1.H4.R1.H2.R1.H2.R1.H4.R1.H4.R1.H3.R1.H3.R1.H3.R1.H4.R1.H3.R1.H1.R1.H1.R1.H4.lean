import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29372 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391851) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 9150404814656219037748) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 1022431476971077688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 7674566193072293806102) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 1026916381478387758) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 9372026955618059157562) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 8191048000041778364428) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389599349) (lf 8191201130125690634266) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1144040758115811430) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308765289750265880) (lf 136355548954736) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 7305604285601620901902) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114718431) (lf 7674692308155511570480) (lf 17114718431) (lf 17114718431))) (node (node (lf 51131384602653) (lf 1144013269854748702) (lf 51131384602653) (lf 51131384602653)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 990876586591076372) (lf 1876069) (lf 1876069)) (lf 3522863))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 9371972909123995729972) (lf 1400971) (lf 1400971)) (node (lf 130306960629901) (lf 1022438074980466758) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 8117360108436166410262) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758505101) (lf 981886982274367546) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 8117360102938608271372) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8191093047033168429088) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 131948911771676) (lf 1677910037) (lf 1677910037)) (node (lf 9150418326558640242840) (lf 1022418279878557708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510733439131) (lf 7674584203072756809742) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 8191246184813662093372) (lf 3211529) (lf 3211529))) (node (node (lf 10551960966121102983182) (lf 14630469662) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 98530627489893313900199942) (lf 1130522264061280282) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 990882084149297172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 319495) (lf 95666571690012) (lf 319495) (lf 319495)) (node (lf 15906349221) (lf 8486466144289054965814) (lf 15906349221) (lf 15906349221)) (node (lf 122609573945547) (lf 8190993956846249820172) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718383) (lf 8191345243114743496726) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 1144026464464650316) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 9298239990318203011150) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 8117540246923703418892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8120901689) (lf 8191183119025716002848) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1130494775464869902) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853197) (lf 7305757407988951777294) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 12013838499) (lf 98967723868206) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1022439171941974048) (lf 5973286981) (lf 5973286981)) (node (lf 1117019166727536808) (lf 990895278289027092) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3440975))) (node (node (node (lf 1646727) (lf 119855827861534) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 8412679170193105797178) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 5903633720499123699724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 7674593216869081333786) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 16107044869) (lf 14027071633) (lf 14027071633)) (node (lf 12416639143) (lf 126458467762266) (lf 12416639143) (lf 12416639143)) (node (lf 122609976533143) (lf 5903633721598635327502) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 8191327234213792120864) (lf 2072701) (lf 2072701))) (node (node (lf 981886983751221386) (lf 16912449564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 2089143) (lf 124807723646996) (lf 2089143) (lf 2089143)) (node (lf 122610245099727) (lf 828744798566531092) (lf 122610245099727) (lf 122610245099727)) (lf 3277089)) (node (node (lf 88858040197222780681601030) (lf 117659421818926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1022431475763118118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 6493947550754970746902) (lf 2056429) (lf 2056429)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 8855274923874838855732) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1022438074309378108) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 6789140491931134230550) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 8855365009061525962828) (lf 1450153) (lf 1450153)) (node (lf 1080978823360118928) (lf 6789122472035066576908) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389566517) (lf 7674737332057157451802) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 1144052852743716988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639145) (lf 139654620758136) (lf 12416639145) (lf 12416639145)) (node (lf 1117012018962432152) (lf 6125039686479826386958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523817073) (lf 8117450194722365145136) (lf 8523817073) (lf 8523817073))) (node (node (lf 51131384569869) (lf 1080966172666970142) (lf 51131384569869) (lf 51131384569869)) (node (lf 14161600707) (lf 1022439171270885398) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 792721498568917012) (lf 15906676933) (lf 15906676933)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 9372080995515052818484) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1022438075651555408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 8117396137233185439766) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 1026922978682372154) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 117661569302606) (lf 12282388627) (lf 12282388627)) (node (lf 120960776290500) (lf 8117396131735627300876) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712130743) (lf 7969741125347505913888) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825410069) (lf 11677319196) (lf 3825410069) (lf 3825410069)) (node (lf 11585104750433446215706) (lf 1022435872064864268) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 122610245001371) (lf 6936723447322287325198) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 18144022470673) (lf 1144034160575987742) (lf 18144022470673) (lf 18144022470673)) (node (lf 127007486173379) (lf 1130525562596212762) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175128745) (lf 846773490995822612) (lf 16175128745) (lf 16175128745)) (lf 3473723))) (node (node (node (lf 1368199) (lf 112159112134684) (lf 1368199) (lf 1368199)) (node (lf 1062952877965000868) (lf 125356540198966) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912858267791) (lf 738667307118788620) (lf 114912858267791) (lf 114912858267791)) (node (lf 7583965233) (lf 6789122479731647971354) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957261) (lf 1135020364721520718) (lf 5435957261) (lf 5435957261)) (node (lf 103366442524850) (lf 8412697199984778100822) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311441748167) (lf 720654007852498958) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 8191201133424225517600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50029859676187) (lf 1080977167783411740) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548475) (lf 1022424877082640398) (lf 1548475) (lf 1548475)) (node (lf 138553297944780) (lf 8191201123528620867598) (lf 138553297944780) (lf 138553297944780)) (lf 3293461)) (node (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1022420480512458788) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 990899676335603732) (lf 893027) (lf 893027)) (lf 3293521))) (node (node (node (lf 1646725) (lf 131950321729566) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 8855419042361449857082) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 8117243009348296425484) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 6936768489915630878746) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 139652607492186) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 7231799294908138962958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389500989) (lf 7674692301558441803812) (lf 8389500989) (lf 8389500989))) (node (node (lf 51129505521691) (lf 1080990361923141660) (lf 51129505521691) (lf 51129505521691)) (node (lf 139650460467374) (lf 124809334456340) (lf 139650460467374) (lf 139650460467374)) (node (lf 1144036915530088654) (lf 936831191234035732) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3227941)) (node (node (lf 6715398561535624495238) (lf 8412697177994545545262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 1022418282294476848) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 7305604289999667413014) (lf 2056431) (lf 2056431)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 1450153) (lf 117659824472116) (lf 1450153) (lf 1450153)) (node (lf 130306155323589) (lf 1022425980218163268) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 6789149499130388987926) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 1026919680147488820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 8412697194487219961932) (lf 16174686377) (lf 16174686377)) (node (lf 1761491) (lf 7674566187574735667212) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 8191291202118238208026) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782161559) (lf 100059182252060) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 124803965157388) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 7231844330904412749838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 211114555015280) (lf 8117414170323392626744) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 18144022421519) (lf 13690830878) (lf 18144022421519) (lf 18144022421519)) (node (lf 13758931139) (lf 1022407285701640218) (lf 13758931139) (lf 13758931139)) (node (lf 13208400242012121219142) (lf 891800691847462932) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424567))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 8412553067204515938358) (lf 11476967565) (lf 11476967565)) (node (lf 52232238784583) (lf 1022439175968505948) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 8191201127926667378710) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 1135009369739460666) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 9298140911126400680014) (lf 1482805) (lf 1482805)) (node (lf 14765719748) (lf 8117414146134136815628) (lf 14765719748) (lf 14765719748)) (node (lf 16577781975) (lf 7305703374689027883040) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 1026919677798285340) (lf 5973155865) (lf 5973155865)) (node (lf 12685107355) (lf 1130525561656688652) (lf 12685107355) (lf 12685107355)) (node (lf 9224362949183415074970) (lf 7674638246268285353998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 8191345269503022563398) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836638056464) (lf 16643981342) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8486430125394151096454) (lf 1022418281220735008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175112361) (lf 999895880608120852) (lf 16175112361) (lf 16175112361)) (lf 3350935))) (node (node (node (lf 598033) (lf 1105948) (lf 598033) (lf 598033)) (node (lf 1062952877964951692) (lf 138550679928886) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 113813078204559) (lf 846753699786293260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174948529) (lf 7674566195271317061658) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731956877) (lf 1144031962157006934) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 828740400520003598) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 7674737335355692335136) (lf 1024123) (lf 1024123))) (node (node (lf 50031738740763) (lf 1080983764853276700) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 124804636262420) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938719) (lf 8191246159524894654478) (lf 52232909938719) (lf 52232909938719)) (lf 3277079)) (node (node (lf 15369281699) (lf 8043699246124900122670) (lf 15369281699) (lf 15369281699)) (node (lf 1646789) (lf 1022438072698765348) (lf 1646789) (lf 1646789)) (node (lf 909387) (lf 999907975236206612) (lf 909387) (lf 909387)) (lf 3473751))) (node (node (node (lf 1384601) (lf 139646903238686) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540220432) (lf 6493947545257412608012) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023603) (lf 8191147086930162090010) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 17046741118) (lf 12013723795) (lf 12013723795)) (node (lf 12282290327) (lf 131956697071716) (lf 12282290327) (lf 12282290327)) (node (lf 9076798001593970114710) (lf 8117243010447808053262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000063164) (lf 8117360117232259432486) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 33537051025421) (lf 11677319198) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 1130488178931875862) (lf 1515697) (lf 1515697)) (node (lf 139652943757518) (lf 747682203089190932) (lf 139652943757518) (lf 139652943757518)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 131953073193006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 1022431476434206768) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 8191048005539336503318) (lf 1859755) (lf 1859755)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 136351522422836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 1022439174357893188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 8191102048734865047574) (lf 1941709) (lf 1941709))) (node (node (lf 9887797105876965343236) (lf 12214919222) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 6789194529629104635916) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 117653515780124) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614280873) (lf 1130491476795719692) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610379350227) (lf 8117288046444081840142) (lf 122610379350227) (lf 122610379350227)) (node (lf 3416479) (lf 8191291218610912624696) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 1135020364117164062) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412634141899923931268) (lf 1130506870898262042) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 999887084514967572) (lf 16040911015) (lf 16040911015)) (lf 3178809))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 15906250917) (lf 9298077847537477845046) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929465414) (lf 5903597691702104670220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 8191246163922941165590) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 1144016568994218042) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 136353267253326) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 8117459182130410602508) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 6936804522011184791584) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 12214255644) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 1022401787338113038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398229021) (lf 7305739393590442262542) (lf 51133398229021) (lf 51133398229021)) (lf 3211535)) (node (node (lf 1335331) (lf 1080990361923141662) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1022431475360464928) (lf 4899528773) (lf 4899528773)) (node (lf 16712081577) (lf 990893079265738772) (lf 16712081577) (lf 16712081577)) (lf 3227975))) (node (node (node (lf 1106053) (lf 95666571690014) (lf 1106053) (lf 1106053)) (node (lf 11142328842871013457958) (lf 113262180548666) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 131406606491791) (lf 972854491231715340) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 6936714446720102334490) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 15301910628) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 8855473100950141190230) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976631495) (lf 936826793187508238) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072827) (lf 7969930276531855818784) (lf 2072827) (lf 2072827))) (node (node (lf 119857170497674) (lf 15301640220) (lf 119857170497674) (lf 119857170497674)) (node (lf 1532087) (lf 124805710135316) (lf 1532087) (lf 1532087)) (node (lf 69825364418639) (lf 8191345238716696985614) (lf 69825364418639) (lf 69825364418639)) (lf 3522847)) (node (node (lf 8412526037914533249156) (lf 9298077843139431333934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1130504672680280102) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 999920069864292372) (lf 614443) (lf 614443)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 837765197128482862) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 138550948364346) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858316945) (lf 7305604284502109274124) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859795) (lf 7305757414586021543962) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 1135032459483644004) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (node (lf 1549304248486395928) (lf 6493947546356924235790) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2089087) (lf 8191201136722760400934) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477269) (lf 981883680853491742) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090977) (lf 1130494776001740822) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 882790193923571732) (lf 1876195) (lf 1876195)) (lf 3408175)) (node (node (lf 3825541159) (lf 9150666020136072118318) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 1130525564072607792) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 6789122477532624715798) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383))))) (node (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 8043618184630142189620) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 1022438074040942648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 7969714098252183502870) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 1135002772535476270) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 9298276008120105762874) (lf 11879702697) (lf 11879702697)) (node (lf 1080978823360118984) (lf 6051252709085342334988) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121131109) (lf 7674728324857902694426) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1135039056419192944) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 138554572243056) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 7674539167076483022862) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555360443678942) (lf 8117414165925346115632) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 33537050976269) (lf 12214255646) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 1022431474689376278) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382426180) (lf 999883785980035092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211569))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 9371981916323250487348) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1130524466037358662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 8191147084731138834454) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 12483338298) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 9298185946023162839116) (lf 12148170899) (lf 12148170899)) (node (lf 14832836819) (lf 8191147079233580695564) (lf 14832836819) (lf 14832836819)) (node (lf 17114800375) (lf 6494001599448057430048) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 138546786844700) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1022420478901846028) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 8117306060842591354894) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 8117504244514963456060) (lf 3227913) (lf 3227913))) (node (node (lf 10551960966121102950414) (lf 1080983764853276702) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 127007486189767) (lf 1022438072027676698) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128805) (lf 828753594659684372) (lf 16175128805) (lf 16175128805)) (lf 3359035))) (node (node (node (lf 581639) (lf 98959536390151) (lf 581639) (lf 581639)) (node (lf 15906152589) (lf 119858981978166) (lf 15906152589) (lf 15906152589)) (node (lf 114912858300559) (lf 675616911396077580) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 6051252716781923729434) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 981897977524863054) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 9372026966613175435342) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 8191345237617185357836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 7674692299359418548256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 17044376608787) (lf 1144016568389681180) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723570810909) (lf 1022413881966198798) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 7674692289463813898254) (lf 16980353243) (lf 16980353243)) (lf 3195157)) (node (node (lf 11476983971) (lf 9371756733043346669614) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 1130525562998865952) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664419893416) (lf 999902477677985812) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3457359))) (node (node (node (lf 1187973) (lf 1089566) (lf 1187973) (lf 1187973)) (node (lf 11879702695) (lf 8855401027962940342330) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125265038) (lf 6493929530858903093260) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 8117315074638915878938) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 16107217008) (lf 14027202705) (lf 14027202705)) (node (lf 12416639127) (lf 131956025983066) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068439) (lf 6493929531958414721038) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566557) (lf 8191345248612301635616) (lf 8389566557) (lf 8389566557))) (node (node (lf 18143888236565) (lf 17046683676) (lf 18143888236565) (lf 18143888236565)) (node (lf 2089135) (lf 124807857881108) (lf 2089135) (lf 2089135)) (node (lf 140202699612375) (lf 846759197344448532) (lf 140202699612375) (lf 140202699612375)) (lf 3326241)) (node (node (lf 88859811120682653817520134) (lf 8855401021365870575662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 1022435873809694758) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 6789095455934860443670) (lf 1941707) (lf 1941707)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 9371783757939645825076) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 1130524465366270012) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 6936714444521079078934) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 927840488345157684) (lf 13624270987) (lf 13624270987)) (node (lf 1450129) (lf 117661435084876) (lf 1450129) (lf 1450129)) (node (lf 1080978823360086160) (lf 6936696424625011425292) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852564533) (lf 8117459189826991996954) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 1144052852877934716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 139654889193596) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (node (lf 8389599345) (lf 8117504237917893689392) (lf 8389599345) (lf 8389599345))) (node (node (lf 18144022454295) (lf 1116994970222805022) (lf 18144022454295) (lf 18144022454295)) (node (lf 8338874188302428700867) (lf 1130525562327777302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 828750296124751892) (lf 15369543845) (lf 15369543845)) (lf 3326257))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 11879669925) (lf 7527109351664846848054) (lf 11879669925) (lf 11879669925)) (node (lf 8707854107422429315212) (lf 1022439175163199568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 8191183113528157863958) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 1080966174076698682) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824099) (lf 8855401038958056620110) (lf 12550824099) (lf 12550824099)) (node (lf 14765719762) (lf 8191183108030599725068) (lf 14765719762) (lf 14765719762)) (node (lf 17114783975) (lf 8191102054232423186464) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 1080959575597105180) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1022438071088152588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 7305658328797149446158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765))) (node (node (lf 10625473221738958618640) (lf 15301640222) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 1022407286104293408) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999689) (lf 891809487940616212) (lf 16711999689) (lf 16711999689)) (lf 3506491))) (node (node (node (lf 1630343) (lf 113258757996572) (lf 1630343) (lf 1630343)) (node (lf 1062946280492531852) (lf 126456051843126) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131406606508239) (lf 747674506507747340) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194321) (lf 6936696432321592819738) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288604689) (lf 1135020364855738446) (lf 3288604689) (lf 3288604689)) (node (lf 101167217918116) (lf 9298140915524447191126) (lf 101167217918116) (lf 101167217918116)) (node (lf 119311441748119) (lf 738668406630416398) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711884985) (lf 7305793446681575456800) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738724379) (lf 14362001436) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 1022431474152505358) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 7305793436785970806798) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 55528894275619) (lf 9297978763947629002798) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646791) (lf 1022424878559035428) (lf 1646791) (lf 1646791)) (node (lf 893003) (lf 999906875724562452) (lf 893003) (lf 893003)) (lf 3342673))) (node (node (node (lf 1253521) (lf 136348502523934) (lf 1253521) (lf 1253521)) (node (lf 11745452175) (lf 9150566947541339553850) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434569) (lf 8191029985643268849676) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056439) (lf 7305703371390492999706) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 9298194960918998990938) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389369917) (lf 8117414159328276348964) (lf 8389369917) (lf 8389369917))) (node (node (lf 15944730714125) (lf 1144040757645852700) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 138003473989652) (lf 1548473) (lf 1548473)) (node (lf 122610177982670) (lf 990874387567788052) (lf 122610177982670) (lf 122610177982670)) (lf 3260709)) (node (node (lf 8486285992611741450374) (lf 9298140893534214635566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022420481317765168) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 7674539171474529533974) (lf 1958091) (lf 1958091)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1515689) (lf 119858847760436) (lf 1515689) (lf 1515689)) (node (lf 114912724033677) (lf 1022431477776384068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 6936723451720333836310) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 1035926879268028468) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 8486484170782192386124) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 7969714092754625363980) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 8191327230915257237530) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 102258473943068) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 1022401787203895308) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 7305631307199385174030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 8191201146618365050936) (lf 3227907) (lf 3227907))) (node (node (lf 52229017165847) (lf 963883575726948382) (lf 52229017165847) (lf 52229017165847)) (node (lf 15369543875) (lf 1022413882771505178) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219110) (lf 936836688792256532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473719))) (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 9297996782744185028662) (lf 12684976269) (lf 12684976269)) (node (lf 44535523106831) (lf 1130525567025397852) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 7305793441184017317910) (lf 17114734831) (lf 17114734831))) (node (node (lf 927820697673220230) (lf 1144016568389681157) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834789) (lf 125358150811726) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 8191201122429109239820) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 7674638256163890004000) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780631) (lf 1080962874132037660) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 124804099375118) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 8117360104038119899150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 8191345275000580702288) (lf 3293453) (lf 3293453))) (node (node (lf 1297054836638023696) (lf 16912449566) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8486466154191170060422) (lf 1022420480244023328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983305) (lf 846777889042399252) (lf 16711983305) (lf 16711983305)) (lf 3547567))) (node (node (node (lf 335897) (lf 126452897726492) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 882782497342128140) (lf 122609439694991) (lf 122609439694991)) (node (lf 1085498367919390896) (lf 7969714100451206758426) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715087) (lf 14630821978) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 138552827412566) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 846754799297921038) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 7969885240535582031904) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 1117012562409111580) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548469) (lf 124804904730644) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 8117504219226196017166) (lf 69825364451407) (lf 69825364451407)) (lf 3408159)) (node (node (lf 125906229436579) (lf 112161863598126) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 1022413883576811558) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 990906273405468692) (lf 909355) (lf 909355)) (lf 3227993))) (node (node (node (lf 1646745) (lf 139647037456414) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 6789095450437302304780) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056419) (lf 6936804518712649908250) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (node (lf 16577388711) (lf 136354743648356) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 8191029986742780477454) (lf 1777753) (lf 1777753)) (node (lf 139104999932092) (lf 7674674288259443916838) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 51129237069837) (lf 1035923578652311582) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 1022405086409916438) (lf 1515681) (lf 1515681)) (node (lf 1859683) (lf 792718200033984532) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022435874480783408) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 6051252714582900473878) (lf 2056395) (lf 2056395)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1433771) (lf 138550545711156) (lf 1433771) (lf 1433771)) (node (lf 130306960629957) (lf 1130525565414785092) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 6936768487716607623190) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461060) (lf 1135007170581987382) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 6936768482219049484300) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 6936714450018637217824) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198214) (lf 119852807471132) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 136901614280857) (lf 1022407284762116108) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610379350219) (lf 8191075022739054264334) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 8191345261806441168952) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 14362001438) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 1022424877887946778) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 792723697592205332) (lf 16577781927) (lf 16577781927)) (lf 3211577))) (node (node (node (lf 1613957) (lf 3277185) (lf 1613957) (lf 1613957)) (node (lf 12685025421) (lf 113261912113206) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929465358) (lf 6493893502061884063756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8117504223624242528278) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 981896877879017548) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8191246158425383026700) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147449) (lf 7674674284960909033504) (lf 8121147449) (lf 8121147449))) (node (node (lf 14563942553) (lf 918836583665713180) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 1130488178395004942) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 7674674275065304383502) (lf 68725718605853) (lf 68725718605853)) (lf 3244303)) (node (node (lf 2617548835) (lf 1135033558256893982) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1022435873407041568) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664420122824) (lf 999900278654697492) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3260743))) (node (node (node (lf 1187975) (lf 98965106622494) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013457934) (lf 8855364999165921312826) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781650092566125297862) (lf 990868890009632780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 7674584209669826576410) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 15301927012) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9372026971011221946454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 990869989521260558) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 8117504229121800667168) (lf 2089211) (lf 2089211))) (node (node (lf 119859250946194) (lf 15435874332) (lf 119859250946194) (lf 119859250946194)) (node (lf 1532079) (lf 124806381305876) (lf 1532079) (lf 1532079)) (node (lf 52232641437727) (lf 693636807732150292) (lf 52232641437727) (lf 52232641437727)) (lf 3178785)) (node (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022420480646676518) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 5903651740395191353366) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835))) (node (node (node (lf 1812045835) (lf 918829990421299246) (lf 1812045835) (lf 1812045835)) (node (lf 1369155862660448272) (lf 139650460008506) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595529) (lf 7674539165976971395084) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 7674692296060883664922) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1144039658604183652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 6789095451536813932558) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529118) (lf 8117504232420335550502) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129505521685) (lf 12080021534) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685025441) (lf 1022413882503069718) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 891797393312530452) (lf 1892579) (lf 1892579)) (lf 3440943)) (node (node (lf 3288670245) (lf 9298239972726016966702) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1022420481854636088) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 6936696430122569564182) (lf 7584194661) (lf 7584194661)) (lf 3506535))))) (node (node (node (node (node (lf 548871) (lf 3506539) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 1130525564609478712) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 8117288050842128351254) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 1135002772669693998) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 9372080998813587701818) (lf 11879702673) (lf 11879702673)) (node (lf 941365585509941392) (lf 6125039685380314759180) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131061) (lf 8117450182627737239578) (lf 8121131061) (lf 8121131061))) (node (node (lf 47830836387863) (lf 1135043454465704056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 139654083887216) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 8117261024846317568014) (lf 16711885001) (lf 16711885001)) (node (lf 8523849849) (lf 8191201142220318539824) (lf 8523849849) (lf 8523849849))) (node (node (lf 51129237020685) (lf 981886979388424222) (lf 51129237020685) (lf 51129237020685)) (node (lf 5570601027) (lf 1022435872735952918) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 738678302235164692) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 9298239976024551850036) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1022439174492110918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 6936804516513626652694) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 12483354682) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 9371972922318135263308) (lf 12550856883) (lf 12550856883)) (node (lf 14564352197) (lf 6936804511016068513804) (lf 14564352197) (lf 14564352197)) (node (lf 16712130791) (lf 6789149504627947126816) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 139646432690204) (lf 3825410071) (lf 3825410071)) (node (lf 11585104750433446281258) (lf 1022424876948422668) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610245066955) (lf 8191093037137563779086) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 8191291220809935880252) (lf 3260681) (lf 3260681))) (node (node (lf 10551960965571011592206) (lf 1117012562409111582) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127008023060679) (lf 1130524463084568602) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999717) (lf 936839987327189012) (lf 16711999717) (lf 16711999717)) (lf 3391803))) (node (node (node (lf 1171591) (lf 98965106622492) (lf 1171591) (lf 1171591)) (node (lf 15906349197) (lf 8412697182392592056374) (lf 15906349197) (lf 15906349197)) (node (lf 122609573945543) (lf 693631310173995020) (lf 122609573945543) (lf 122609573945543)) (node (lf 1974385) (lf 6125039693076896153626) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 13825515598) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 9372081009808703979598) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 675618010907705358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130777) (lf 7969840204539308245024) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044376608779) (lf 13690830876) (lf 17044376608779) (lf 17044376608779)) (node (lf 1423205656064114740) (lf 1022420479036063758) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 139103053766861) (lf 7969840194643703595022) (lf 139103053766861) (lf 139103053766861)) (lf 3227925)) (node (node (lf 12013854883) (lf 7527091332868290822190) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1022413883442593828) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664285675688) (lf 891820483057057812) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3244369))) (node (node (node (lf 1253509) (lf 1105950) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 9298122885732774887482) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 6936651388628737638412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 8191102050933888303130) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 16107044871) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 136354072559706) (lf 16577405111) (lf 16577405111)) (node (lf 135804116066455) (lf 6789077437138304417806) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566525) (lf 8117360116132747804708) (lf 8389566525) (lf 8389566525))) (node (node (lf 18143888236557) (lf 1135032458745249820) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114292407) (lf 124808529051668) (lf 17114292407) (lf 17114292407)) (node (lf 140202699612367) (lf 882787994900283412) (lf 140202699612367) (lf 140202699612367)) (lf 3178789)) (node (node (lf 88859811120685952419553286) (lf 9298122879135705120814) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 1022438072832983078) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 6936669408524805292054) (lf 1941675) (lf 1941675)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 1384613) (lf 112162266251316) (lf 1384613) (lf 1384613)) (node (lf 121509793849485) (lf 1022439173821022268) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974509) (lf 8117306065240637866006) (lf 1974509) (lf 1974509))) (node (node (lf 11476885643) (lf 12080685108) (lf 11476885643) (lf 11476885643)) (node (lf 1974449) (lf 8855401037858544992332) (lf 1974449) (lf 1974449)) (node (lf 1080978823225868432) (lf 7231844329804901122060) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023543) (lf 8191246166121964421146) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 95660598870044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 9371981942711529554020) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 6789122473134578204686) (lf 52232909905995) (lf 52232909905995)) (node (lf 211114689265776) (lf 8191345257408394657840) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 18144022454287) (lf 1135009369000722462) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 1022405086678351898) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 846764694902669332) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 7896044233139708969014) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898083468) (lf 1130524467245318232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7674692293861860409366) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 1116994971229945914) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 9298122896727891165262) (lf 12550824083) (lf 12550824083)) (node (lf 14497235140) (lf 7674692288364302270476) (lf 14497235140) (lf 14497235140)) (node (lf 17114783959) (lf 6789194540624220913696) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 1144009971319816220) (lf 3825475609) (lf 3825475609)) (node (lf 11585104749883086422042) (lf 1130524462145044492) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675162) (lf 7674593210272011567118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 8191291225207982391364) (lf 3195149) (lf 3195149))) (node (node (lf 10625473221738958618640) (lf 15435874334) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023109831) (lf 1022408385615937568) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999657) (lf 936845484885409812) (lf 16711999657) (lf 16711999657)) (lf 3522875))) (node (node (node (lf 204817) (lf 119855693643804) (lf 204817) (lf 204817)) (node (lf 1062952877965000844) (lf 131953610063926) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122609573945487) (lf 792710503452540940) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177937) (lf 7231844337501482516506) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (node (lf 103366241173668) (lf 125358687682646) (lf 103366241173668) (lf 103366241173668)) (node (lf 122610110881991) (lf 747675606019375118) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708208312) (lf 7674728328156437577760) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 32437673615379) (lf 1080981565829988380) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685107381) (lf 1022439170734014478) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 7674728318260832927758) (lf 52232909938767) (lf 52232909938767)) (lf 3211543)) (node (node (lf 10773132748219717271556) (lf 102266258800686) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399365) (lf 1022425978070679588) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 936857579513495572) (lf 892971) (lf 892971)) (lf 3408215))) (node (node (node (lf 1384593) (lf 138547391594526) (lf 1384593) (lf 1384593)) (node (lf 11745419407) (lf 9298140900131284402234) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226540220488) (lf 5903651734897633214476) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023651) (lf 7674638252865355120666) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 16912523388) (lf 1812127763) (lf 1812127763)) (node (lf 12282388647) (lf 9372081016405773746266) (lf 12282388647) (lf 12282388647)) (node (lf 9076770979996205891734) (lf 7674521152677973508110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 7674728330355460833316) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537051025429) (lf 1135039055815114780) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548465) (lf 124809468690452) (lf 1548465) (lf 1548465)) (node (lf 139652943790294) (lf 999881586956746772) (lf 139652943790294) (lf 139652943790294)) (lf 3309861)) (node (node (lf 8486322021408760414342) (lf 125356003328046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 1022424879364341808) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 7969687076654419230742) (lf 1958059) (lf 1958059)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1022435875822960708) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 7305658333195195957270) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887580933094851559428) (lf 1135006071204577332) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 9298140910026889052236) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8117288045344570212364) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8191345245313766752282) (lf 8121147447) (lf 8121147447))) (node (node (lf 819738705199775878) (lf 112155286552604) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 1130488178260787212) (lf 12416622745) (lf 12416622745)) (node (lf 104576584816600607743361050) (lf 7674566188674247294990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 8191237175415384080440) (lf 3260675) (lf 3260675))) (node (node (lf 52229017165839) (lf 13825064990) (lf 52229017165839) (lf 52229017165839)) (node (lf 13758963909) (lf 1022418280818081818) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 972865486348091412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506487))) (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 8043699250522946633782) (lf 12685025445) (lf 12685025445)) (node (lf 52232238784527) (lf 639588114242846732) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194319) (lf 7674728322658879438870) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 1144016568860000314) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 126457662455886) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 8117450174931155845132) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 8117360113933724549152) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 1144013269854748700) (lf 12416393367) (lf 12416393367)) (node (lf 12550824091) (lf 1022399588314824718) (lf 12550824091) (lf 12550824091)) (node (lf 1810525) (lf 8191147080333092323342) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 1297054836503805968) (lf 17046683678) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466157489772093574) (lf 1022424878290599968) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711983273) (lf 936849882931986452) (lf 16711983273) (lf 16711983273)) (lf 3195205))) (node (node (node (lf 598041) (lf 138547525812252) (lf 598041) (lf 598041)) (node (lf 26941189349391) (lf 112162668904506) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439662223) (lf 891789696731086860) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 8117288053041151606810) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 14630838362) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 882783596853755918) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 8117459193125526880288) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868939) (lf 1135026961187029020) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 124805307432980) (lf 16980091061) (lf 16980091061)) (node (lf 52232909873183) (lf 8191291195521168441358) (lf 52232909873183) (lf 52232909873183)) (lf 3473695)) (node (node (lf 12148088997) (lf 8412634127599762243630) (lf 12148088997) (lf 12148088997)) (node (lf 1712329) (lf 1130500274633703462) (lf 1712329) (lf 1712329)) (node (lf 811083) (lf 999913472794427412) (lf 811083) (lf 811083)) (lf 3277145))) (node (node (node (lf 1646761) (lf 810743599364210734) (lf 1646761) (lf 1646761)) (node (lf 1369121227842846736) (lf 131953878499386) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396716465226405969936) (lf 6936669403027247153164) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056403) (lf 8117396139432208695322) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1035953267547095140) (lf 12013756563) (lf 12013756563)) (node (lf 16577388695) (lf 138553766936676) (lf 16577388695) (lf 16577388695)) (node (lf 1549287205854838808) (lf 5903651735997144842254) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1139548160517701820) (lf 7674692302657953431590) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51131384569883) (lf 1080959575597105182) (lf 51131384569883) (lf 51131384569883)) (node (lf 1450145) (lf 1130491477466808342) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 828746997589819412) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 2751782949) (lf 138550143057966) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022438073504071728) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 6125039690877872898070) (lf 2056363) (lf 2056363)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 139650057355316) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 1022431477910601798) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7231916392896497319958) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 1135007170716205110) (lf 9731940491) (lf 9731940491)) (node (lf 12282405043) (lf 136353133035596) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7674584212968361459744) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 245788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622825) (lf 1022408384273760268) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 6936714440123032567822) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 7674728343549600366652) (lf 3547567) (lf 3547567))) (node (node (lf 52228882882575) (lf 1080981565829988382) (lf 52228882882575) (lf 52228882882575)) (node (lf 56630687899719) (lf 1022431474957811738) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 882795691481792532) (lf 15503777959) (lf 15503777959)) (lf 3227961))) (node (node (node (lf 122887) (lf 3342721) (lf 122887) (lf 122887)) (node (lf 15906250893) (lf 8043744286519220420662) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644900102929432590) (lf 6936615359831718608908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 8191291199919214952470) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 13691297868) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 139651802185806) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 8117504218126684389388) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131097) (lf 7969822190140798730272) (lf 8121131097) (lf 8121131097))) (node (node (lf 14564139161) (lf 12482723868) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504349) (lf 1022405085873045518) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718491165) (lf 8117396132835138928654) (lf 68725718491165) (lf 68725718491165)) (lf 3260687)) (node (node (lf 11208532131) (lf 1135039055815114782) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1022438072430329888) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664420122792) (lf 936852081955274772) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3342667))) (node (node (node (lf 1253511) (lf 102263507337246) (lf 1253511) (lf 1253511)) (node (lf 11142328842871013425166) (lf 9298086856935755857978) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8191291231262545068174) (lf 999876089398591500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 6789149501329412243482) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 15436128358) (lf 14026940557) (lf 14026940557)) (node (lf 12416639155) (lf 9372081014206750490710) (lf 12416639155) (lf 12416639155)) (node (lf 118211661586583) (lf 999877188910219278) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 8191291205416773091360) (lf 2056411) (lf 2056411))) (node (node (lf 119859250946186) (lf 16107044892) (lf 119859250946186) (lf 119859250946186)) (node (lf 2089147) (lf 124806918242324) (lf 2089147) (lf 2089147)) (node (lf 69825364418591) (lf 720658405899026452) (lf 69825364418591) (lf 69825364418591)) (lf 3211553)) (node (node (lf 30239724199971) (lf 8855364992568851546158) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107537483) (lf 1022424878693253158) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 6051225692985136201750) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 1812062219) (lf 11678031918) (lf 1812062219) (lf 1812062219)) (node (lf 1450159) (lf 9371972912422530613306) (lf 1450159) (lf 1450159)) (node (lf 132505178595473) (lf 7969687071156861091852) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 7969840201240773361690) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 1135033558861054054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511025036863824265240) (lf 138553901154406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711885015) (lf 6936669404126758780942) (lf 16711885015) (lf 16711885015)) (node (lf 17114783983) (lf 8191291208715307974694) (lf 17114783983) (lf 17114783983))) (node (node (lf 33537319477261) (lf 1116991671687872542) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416589985) (lf 1022420479572934678) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 936833390257324052) (lf 1859779) (lf 1859779)) (lf 3457327)) (node (node (lf 3825541157) (lf 9372080992216517935150) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 1022424879901212728) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 7231844335302459260950) (lf 8389533805) (lf 8389533805)) (lf 3539303))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1384615) (lf 8412553066105004310580) (lf 1384615) (lf 1384615)) (node (lf 114912724082829) (lf 1022424880169648188) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 8191075027137100775446) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 1144009971790233646) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 113263388508236) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 6493974566855176880140) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566565) (lf 8191237158922709663770) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 1144050653720461432) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711884953) (lf 8191048001141289992206) (lf 16711884953) (lf 16711884953)) (node (lf 8523849841) (lf 7674728336952530599984) (lf 8523849841) (lf 8523849841))) (node (node (lf 51131384569877) (lf 12482723870) (lf 51131384569877) (lf 51131384569877)) (node (lf 13356277955) (lf 1022438071759241238) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 747685501624123412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 9372062981116543303732) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1130525565549002822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 7674674279463350894614) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 1026922978548154426) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388643) (lf 8043744299713359953998) (lf 12282388643) (lf 12282388643)) (node (lf 14832836805) (lf 7674674273965792755724) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 7674593220167616217120) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 927837185984806940) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446281242) (lf 1022431474018287628) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122610245066907) (lf 6789149494732342476814) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8191345264005464424508) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1135026961187029022) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 1022439171539320858) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712081639) (lf 828759092217905172) (lf 16712081639) (lf 16712081639)) (lf 3440955))) (node (node (node (lf 1237127) (lf 100064618266652) (lf 1237127) (lf 1237127)) (node (lf 846773498378748044) (lf 9298140897932261146678) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131405666967751) (lf 720652908340871180) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210993) (lf 6493974574551758274586) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 13825531982) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571364) (lf 119861129461846) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610110882003) (lf 693632409685622798) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130745) (lf 8117414157129253093408) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 13825064988) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 882783598934523918) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 8117414147233648443406) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 8043600166933097791534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 936856480001851412) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 1384581) (lf 126452897726494) (lf 1384581) (lf 1384581)) (node (lf 11879702671) (lf 119859250413626) (lf 11879702671) (lf 11879702671)) (node (lf 1712209) (lf 7231799293808627335180) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6789194537325686030362) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 16107233392) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 6936651389728249266190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389501021) (lf 7674674287159932289060) (lf 8389501021) (lf 8389501021))) (node (node (lf 33537319477275) (lf 1144039658134208540) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114292399) (lf 124809065988116) (lf 17114292399) (lf 17114292399)) (node (lf 140202699579599) (lf 891795194289242132) (lf 140202699579599) (lf 140202699579599)) (lf 3195173)) (node (node (lf 127005875298467) (lf 119858445107246) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 1130525563401519142) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 7231817313704694988822) (lf 1958115) (lf 1958115)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 113261777895476) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 1130525564877914172) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 8191093041535610290198) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 119860458373196) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 7305631306099873546252) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 8117504225823265783834) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279848181766) (lf 98959536406556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614297257) (lf 9372081023002843512934) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961290) (lf 6936696425724523053070) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 211114689233008) (lf 7674692312553558081592) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 52229017165851) (lf 1144016568389681182) (lf 52229017165851) (lf 52229017165851)) (node (lf 11953832472922519257092) (lf 1130491477735243802) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 882793492458504212) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 12684976293) (lf 102266795671606) (lf 12684976293) (lf 12684976293)) (node (lf 1695823) (lf 1022439175700070488) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 8117414151631694954518) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198713999) (lf 1135009369605242938) (lf 113811198713999) (lf 113811198713999)) (node (lf 6863008549520194945170) (lf 119860592590926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14765670596) (lf 7969840193544191967244) (lf 14765670596) (lf 14765670596)) (node (lf 17114783927) (lf 6936768493214165762080) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959257) (lf 12080021532) (lf 5972959257) (lf 5972959257)) (node (lf 12685107379) (lf 1022439170599796748) (lf 12685107379) (lf 12685107379)) (node (lf 9224371956933029609626) (lf 6936768483318561112078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 8191345268403510935620) (lf 3244301) (lf 3244301))) (node (node (lf 1297054836638056472) (lf 16107044894) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 7896134315035445444742) (lf 1022413883174158368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081637) (lf 990888681219162132) (lf 16712081637) (lf 16712081637)) (lf 3326269))) (node (node (node (lf 335889) (lf 1089564) (lf 335889) (lf 335889)) (node (lf 1062952877562298508) (lf 136351656640566) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405666967695) (lf 828739301008375820) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177905) (lf 7305631313796454940698) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436219409) (lf 1135024762902249558) (lf 5436219409) (lf 5436219409)) (node (lf 103366442524836) (lf 131955757547606) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804653084887) (lf 792711602964168718) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056315) (lf 8117450185926272122912) (lf 2056315) (lf 2056315))) (node (node (lf 32437673615371) (lf 14630469660) (lf 32437673615371) (lf 32437673615371)) (node (lf 139100906021045) (lf 1130525561790906382) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 8191237152325639897102) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 12148056227) (lf 9297996778346138517550) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 1022431475628900388) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 990900775847247892) (lf 909411) (lf 909411)) (lf 3424599))) (node (node (node (lf 1646737) (lf 138547525812254) (lf 1646737) (lf 1646737)) (node (lf 16040452239) (lf 9371927876426256826426) (lf 16040452239) (lf 16040452239)) (node (lf 12396576851988690042896) (lf 6125012663782550487052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 8117360110635189665818) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (node (lf 12282388631) (lf 126459138850916) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061472918) (lf 7969669057857863204878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105000063196) (lf 8191291207615796346916) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 51129237069845) (lf 1144052852273938460) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 1022401787874983958) (lf 1548449) (lf 1548449)) (node (lf 139652943790286) (lf 720660604922314772) (lf 139652943790286) (lf 139652943790286)) (lf 3162407)) (node (node (lf 8486322024707362447494) (lf 126455514972206) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893197963) (lf 1022425978875985968) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 8117261029244364079126) (lf 1859787) (lf 1859787)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 131953475846196) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1022438074846249028) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 7969741119849947774998) (lf 2072813) (lf 2072813))) (node (node (lf 81000833945388945089052676) (lf 12214902838) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 8191075021639542636556) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 6493992592248802672672) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 113254932398108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 1022405085738827788) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 7969714093854136991758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 8117504242315940200504) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 1080977167783411742) (lf 17044242358287) (lf 17044242358287)) (node (lf 15369609413) (lf 1022420479841370138) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 990879885126008852) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 112162400469046) (lf 11879620749) (lf 11879620749)) (node (lf 52232104501263) (lf 5682236762817187397644) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 7674737329858134196246) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190414786694) (lf 1144016568389681159) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 131955220676686) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 8191237151226128269324) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372063017957162926262) (lf 8191147090228696973344) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14563877015) (lf 981884780365135900) (lf 14563877015) (lf 14563877015)) (node (lf 12550758555) (lf 1130485979371716622) (lf 12550758555) (lf 12550758555)) (node (lf 68725718605901) (lf 6936804512115580141582) (lf 68725718605901) (lf 68725718605901)) (lf 3162383)) (node (node (lf 10805772432) (lf 1144039658134208542) (lf 10805772432) (lf 10805772432)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 972878680487821332) (lf 16712081609) (lf 16712081609)) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238684) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8412634134196832010298) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 936825693675880460) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 8191075029336124031002) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1135026961925505114) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 9371972927815693402198) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804250415255) (lf 891790796242714638) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 8191246169420499304480) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 1144034160575987740) (lf 102264984453258) (lf 102264984453258)) (node (lf 2072765) (lf 124805575901204) (lf 2072765) (lf 2072765)) (node (lf 69825364451359) (lf 8191327224318187470862) (lf 69825364451359) (lf 69825364451359)) (lf 3490079)) (node (node (lf 15369412773) (lf 8855355985369596788782) (lf 15369412773) (lf 15369412773)) (node (lf 1777865) (lf 1022418281623388198) (lf 1777865) (lf 1777865)) (node (lf 811051) (lf 990910671452045332) (lf 811051) (lf 811051)) (lf 3293529))) (node (node (node (lf 7379454317793767374980) (lf 819750798618968110) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369155862660497424) (lf 136351925076026) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132505178595533) (lf 7231817308207136849932) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056371) (lf 8191183115727181119514) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1135032459349426276) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 139653278580836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 6125012664882062114830) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548160517701820) (lf 8117414160427787976742) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18143888187405) (lf 837768490630152222) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090993) (lf 1022407285433204758) (lf 12685090993) (lf 12685090993)) (node (lf 843875) (lf 846761396367736852) (lf 843875) (lf 843875)) (lf 3244331)) (node (node (lf 3288670247) (lf 139649654702126) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688581) (lf 1022439173015715888) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 6493974572352735019030) (lf 1663147) (lf 1663147)) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1532075) (lf 9298185932829023305780) (lf 1532075) (lf 1532075)) (node (lf 130305886822541) (lf 1022435875957178438) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 7674638250666331865110) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758472331) (lf 927843786745823290) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 7674638245168773726220) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 8117306070738196004896) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 126450682544156) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1022413881831981068) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 7305649321597894688782) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 8191237177614407335996) (lf 3383707) (lf 3383707))) (node (node (lf 10551960966121102983190) (lf 1135024762163740702) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 56630687948871) (lf 1130517866014703642) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 936838887815544852) (lf 131407143297191) (lf 131407143297191)) (lf 3277113))) (node (node (node (lf 188423) (lf 95666437472284) (lf 188423) (lf 188423)) (node (lf 12684927117) (lf 117659958689846) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644899552838074382) (lf 8117206980551277395980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 8191327228716233981974) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 13691314252) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 9371972923417646891086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 8191291194421656813580) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528305946681) (lf 8117396142730743578656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 972878685320454294) (lf 1080966172666970140) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 68723570860085) (lf 1130491476929937422) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287601692) (lf 8191183109130111352846) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3293455)) (node (node (lf 11476967587) (lf 1144046255204073502) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 1130524463487221792) (lf 5436416069) (lf 5436416069)) (node (lf 1080990369708572840) (lf 972880879511109652) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3490125))) (node (node (node (lf 1384583) (lf 113258757996574) (lf 1384583) (lf 1384583)) (node (lf 11142328842320922066958) (lf 117660227125306) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781587041621250719886) (lf 5682272791614206427148) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 6936723453919357091866) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 5682272792713718054926) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056379) (lf 8117540257918819696672) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 16643981340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1499311) (lf 124807186710548) (lf 1499311) (lf 1499311)) (node (lf 69825364353055) (lf 792716001010696212) (lf 69825364353055) (lf 69825364353055)) (lf 3244321)) (node (node (lf 56628540203047) (lf 8043744282121173909550) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 1022425978204897318) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 6125012669280108625942) (lf 1941731) (lf 1941731)) (lf 3473755))) (node (node (node (lf 9597722763) (lf 11678048302) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 9298239979323086733370) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 8117261023746805940236) (lf 132505178579145) (lf 132505178579145)) (node (lf 1126035161941164210) (lf 8117414153830718210074) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182836929063844724740) (lf 1135033558995271782) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 139653412798566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384921) (lf 7231817309306648477710) (lf 14564384921) (lf 14564384921)) (node (lf 17114783967) (lf 8117396151526836600880) (lf 17114783967) (lf 17114783967))) (node (node (lf 51129505521677) (lf 1135006070465789982) (lf 51129505521677) (lf 51129505521677)) (node (lf 103366442483872) (lf 1022424877619511318) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859747) (lf 972862187813158932) (lf 1859747) (lf 1859747)) (lf 3506479)) (node (node (lf 3825606697) (lf 100067638165556) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 1022425979412856888) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 7305631311597431685142) (lf 7584194637) (lf 7584194637)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c4283807708fa40c412b8adf17f140c636e86db15be2d3a538c66b0d9a26ec36d86770dbe13f4538847d00ee04dc17b836893771b7436d86750cd617cc2f486df03de0bc40f5802b0046009c0b0899f0ade0ec44ccc99909e229c24cfc47d00ee140c2b683b308c9266636e86db0cea19ac2b783b1169e2e2c5d484f1184e065c4cf89bb073e26623c3cbd917aa2d040ff86450d720304388883b100e1e1c13d4add851a16e414985810b6e17d418b8add1ed6007480dc1d906d6092256ec5e90ca617d406e836b04991e4640b8790901f205c4078668958b204c3e9473790361cda54bc8130ebd29c636e86db14e22bb4562854d15b929c6538901b159529c62a785591561287e34b862509da13ac2a5839b0df63ef42c84965a0161ea2498c31f05211cb640e872c915304ec448c0df00ed0a4e2d785b70b720a4c1b88293206a2a5c2fa85e90dbe194c57a8a71112203741264891862e22447b588a7067e223a448c8a9067e224247bc0e100ed0a4e33585b90b6e1b341498931152e40d42dc85b70bd2194c81988f691f3069c1bf48f791ee23e450f807692632a5c81a85b90b6e40c4498833d067e2592818c5e90dbe22a44539031207601da498c677059224c281dc653143f03841bf4931943e0d0449850358bd22a5c81a9039851a194a81bc65106fd40d618f866b0d9a194409d837ea06716dc2dc8a718db629c457b4adf89fa15a254bc36b0b5e2bd436d8af70cd616dc2dc86cd067617a414986530a0e29c636e86df14e2236446d8adf00ee11f42408ab3152e154c1ef86050a6e3dcc0a889aa8527141c14988d911b601da818c8a9114e0a42817c7670e4140b67a0878ea04b4094391502b878604bc27c902988ea409e3e9902590261f12811c73b0ed3204c3b4502181ae01da80fc13d00ed407636e86df02b51f8627e84ea82bb1a642a7848f0a221f843f487ab106e0ca42e986fa82b70574010815aa037154c556429185260a4403b50118652404428b501989320e241d75017a00614c42fc84a1093e088410e802ca02b0ab41558fc0a0271b5414d81511e9e1444808c7ad0f661f8a800c6a120013ea636e8fa88f9f205c3e745bd892616f2807c7b30f5940363c9900b90121fe27d7c5db1f5e1ea2804cf61103d401e36b8324a00b3eec2fc4fb18aee3ec2801c5ef0cf214c2800c10705b53ffe1cf85909ffb18243784ffb88ee117a7fcc3e308453fde1e880769e730f9c24985410a613cde36f8f3706723ce415582ad1f8d3fd63b087258e4a015a79bc6df0bee089c1148f369fe71d7c7f8c8130f393fbe10685c28faf1f5c3d0c7e70f413fb624784c29fd718dc32948039006176a7f4c6330e053f9e3068fe587da3f527e1c39f1aa1208636f867d05560ab47e185328e331c644104223844617e27f1c39708453f4e7e987ce9fc319f425547d9905e1f627efc6df0452055419c4fdd80de01cc0db4fdb8c6a3e4a7ecc0ef02393f5e24a8497005913be156867e89d313bc33784e89fab18d42fc4fd3902e20ca7e8c3ef07d600b22cac5770b293f3e2bd863b075a1ac42d04fcd87c63ee27e5c6ad0e053ede3048fb68fff15ec2bf81ea8e3f1c7c3ff85da8e371c6c3f04fc990461f6a7e3c3f31f853f1604781531f870fc40164fc187d20f94016448989121f6a7dfc02902b13ef67d988329f7715f42bf802c9f7318647c94fb78dbe0d2c37847818af2184c7c9471d8e3a1e027dac5930ef63ece40b87f69f630e7c2ca4faf9012200a7d6c28d04913eae10b829b06593ea62a186ee9f4f1f64417881e8efb20243be4fa58efa202441a4fa38602015c3cf8725900e1c927d0c38707613e7e01c8201037a076276cc743103a1d72769c6710cfa139a263c4c7099e19fa35bc6b71da60eec76c46b7877a0f0c76842f38092081c03b850705e6166c35b4f858b3a0f2c7c2459f8af6167c2fc4f9d841a17027cdc049043608740f54f998af215f41cc4ecd9f320eec1dc8ecc9f333b441df8eca9f2f184430585be9f2b2edc1dd8bb89f271b7c10f85f89f0b01247c24f918092081403b4f8f82ae056419b8f8d8a5217e27c5c6dd01463e2610d86191f0f0f9c2fc4f8583da00ac1d94f83878e11142454f8180960f2c03b4f7f81ee124c0ac4f7d8af61b6c355867e9ef7028c30c82489ef30cc40ab4767903a1d9a7bbc201009206f40f64f7584c6012410181ee8f4b0cb40d287538f4a208c3a94f738da23dc428983270fb2196c38f881f0dd93dc636887a30f561c7c38d881f0fc2144428986590b961bb27b7c0a703413db636c860f0de13dae18e831f00ed3da6369869b0df53d9e1ea80769ecb3d94376881f0e3e1e8c40583250bae19a27b2c5c90b9a19a41928f63901e205c3d34f3d89321b7479e853307e20ec27b0c82f0f453d7e36e84930a55122638c88308907120c03784889e6b3cd42994f5d8c2e0d5c1264f5b8db2185c1ab86f09eb30a7c1664f578e9e204c39d4f558d6a19fa7a9c6dd07ce14c237bc6d90c2a1bda7a8c31705913d3e0a8832c9e9b041c0cf4f4b8dba12642b083ed0a553d2636e84990ac20fb42994f4783ae3d162bc83970b193d0e4188f4190461e9279fc29906493cf61f684990a653cee36a8151065120b6417882c9e7314c433e83389e6f14c479ac49f094200b22dec5430a5516ee2dd80750b79) (ReplayFast.packedGroup 6 0x11405c45a18af6168208bc047022d04660238118823b011c08e411b808e046a05bc045016d02c602280b0816701140594115808e04520ecc03903b10e6601d839886731b7c19c458d8af2163237ac6d90de91bc636c86f08ddf1b64377501b808a406a576c6d115d93ce636e8f38917700e445d4b798c1a2de2801c6dd20051ffe02487fe9f3300ec7cc504f82a23dc479d504d86ba056a823c0cf209126e682381df1371412e5a0825ea0930eec46849b99372041c56c504793c6041c4ba504583be2be2821c0b10112022c2fc50418a3a056a81fc3b30afa0e2433f503d98c235740b58ddaa06b19fc07c9034a07317c411482270cfe126c24e802ca06b17c42f780911f7540be2208484a04b18942c9501b81ae110c7d24fb58436035c06e82711eee092a7d2c08b01653e6e022804904e13d8e316855f014e3da47d2825e9e7f2b9c2ab89b295db1b543698aec9b93372402584e88df718a434b86fa9d0b15fc2f881d904950c46147883e861f0c441874e5d8d4e13f43664dfd89fa13a26e4c6a709d213ac1c483b09a2312442564cb582c605dc63f4bd5826e04d436649018c6a0f8c23048f5892619fa187c30f00ed237646e817b02fe317246ecdd902ee330a45dc05f003a0762453cdd519ba10cc6e8489399ea30e40b58cc8911f34446fe81971c9922266838cdd02d63102440ce551c0a065c68c487b8032006c0ac48759b923a140b58cb4909318d423b8652907f18d423e865280b32de401c8059062e0d4c16743f78aee0fda3d1c535095d0fde314869f12010c9617c82be80b323b412a8e5d11761b442d780590b4e0fdc43a888f1112224c2ba821705361e8c19243f791da095445d80590b4e397436885af07ee220445388f5185a1fe62bb87a383be1a7c31487a910121fe42c943f7852e1a2472e86d1006e00e401d860107ee21e4146824b042a17dc41f83250f4620bc40f86ed0a6a14f443d43f78b4e397442483f70c5a1a6c2ba86d1114630b43d4880911ba1fe4480c1df0b25212672e86a31fd2180434486d1114630b43d1882f103e1bb429a863300c600dc01c803b00d20a3412586530bee10ac2428565109214f445e48bb806e00e419d884d851a094202cc88d112e0c3472e80370072019c146824b0b4e17c42fb8f9b0b5e2364009801102ae1aa40328059109a0bdc08b867f09961b32426c6010cfa22ea424c8490a6e213245dc6890da222ec40f882f0f462f5245dc6d1006e00ec3768535109e10ac298853b0a7a22ea47dc361112d0fde2d788fb0b4e0fdc4804e5d807200dc146821f0495368e0b58b8c9b0f391c6c4816b190d30b610b8f3e984f3914642816b1b0d308e72e8da302c63a9243dc42b10f5306e1398258980b123c2a785108f8720243e14bd597aa0a644514bd591462f5443e4bf98fd6322c0b58e4a8fd7058c0bb8c7487ef18042ba86890da200dc01d88b517f2221c10b8299064a0f643d1882f0fd6207c2c186ed0a6a0fdc21588c08993132433f4bf9916a221c10b8299064a18a47d74be7855e19fa5ecc6d717ab085c1924b79806e00e4140821b04952dd62f6865296831df43d44b379ec619a254bc29d152d0976314869f03be3ed412e450d8a1a015a3fbc6d30df515a63fb88170f81095612a8037007217d42b4865104952cb627e84e68fe320243f84a97861a0b2a3e3c6250b211d863e388070ec11c8e409872300ad29c63e581ad0f621d8a468c473204a015a412c057205e07323f7c7ef102e2092448c13500ed095612a8568901b141c366426384c607aa400c801169e2cec270818b166d20060c8818d16e213845d4478791521e1c36647d397862e3c59f84e1032e2dd23a5c81b0e951e1e09c88908ad317a481c429390462034334425585261e1c2dc85810b6e19ac2fa865104aa1b342b487d3003a0c5c80d47d38cd63dac366479d835a1d0e54b874e8d9f20743a145698b6e0a4c3c382550b4e016c05d80dd01c211f424086b90cea15a429a84aa8ad31a1c30085750d9e19d42b48c2d09522efc596812f071a3e842c18c230fde0ef440b84f9104a1f4c376881302fa0b4a2b4c6dd0a911436396872085a71d7c0da42558ca2169c2dc85810c8a1ae4365825501ba038406b847d090213f405d805b0dba1b6c2b483b514e22cc46028bf9184e2f0c5a7802f00f207fc021812d05a62e2c0c8879d04a6095c2868be68f3b09e405487890fce1cfa286c04303de07ac168802b1f460e641dc8c1a85a7016c169825304ae2f9c17881ee85a707fc05d806b00b609e43c288130f3a0c04168811a84ab1b2c32885a70b721a1c30085750db61b3c33b866b0bea17a427e850700ee011c0228049206a09c417b887f1132237c314869f03be164c5a08bd917aa2de43fa87f704aa0b4c41188171002203441985db0cd2123c28686fb11a140ee29b88bea06b1b7446a503381d2042a538c6db14e22b7656e8abd0a9a2b5256ec54f0aa62aa2538c6dd0db6267e5748999955e156456347878b4e16e42db85e9051a194c56e866b0d9a17a42fa86db0dba23bc33a85f30dbe1e1c1af8a7104e207b40158023004e267c1d881610ade2664818c137022929c63358a710d992b7e7f887848f0f19ac36688ef13ea1e1c538c0d70a0e01da4ddc6dd0db62c2c573854f15a51e1e33586cd0db61b7447789bb0f0e)) (q (ReplayFast.packedGroup 6 0x1ede34487b6a1cb0d047b887daa1c73da4870862d13b943863158f68a1bf1a8c86c50dd8c0a1bb286dc6051f4d436618b86cc95b31a7c3508ad8937b26bc4de8b02a1af1f8c38d900f106e20542e98f68937b2b8c4de856d21ae15ba2e7c69b0fba1c6c40788370b9e3da2806c69f03be0fdc80682d6a1af1524809d01321ab2c043828b04a0273974809831706d61b7c0ad893f1732421e4b6895c927f05440a4893ea027124472e84fd210e41a483e9076951b144c28883dd091e2a327fac3df07ba2a22512c29b0682433212dc0a70c5e096a334c151053619a2393c727103d06ae7fa81aa937b28945268535137a268c490c35d13120d8c4ba90131241432617c8e5ca0271b440a58341219123e617c88f88cd3404c28885d70cd1434e2fb824c9fdb041c3508feca1a30f7c053862f087528965128ae2a19f0a6c1934a7f8daa29fa866cf71064d432e09b811a944b14d41ae86d5149a0d8c4ae8149144a29fe58189f1219229d2512cb03068229d2504c0d9084d25b64998a25067a29fa499c34306822822495c6d5126625b4495893f02a20cfc864cf711f55431e2478217202543161f1856aa18708140f750c180da01c40db500582aa054c19b9004a17f01bc1cc50bd892212aa56fcadf04f542ee035848ca173051c19350b7853e0b2285ac33102b538fe71f81911aad42ce12085f8a16304cc08a50af83ae42b6309858ca1570a7c33f50a9811202e2853c227214b08a47eb50a3839e0922850c13900ed427e1d6845aa13b1aac31c86f69fa73f4c261509b80460aba843c6a50af60eb42488e5d09fa421a84cc4930951425e1cd85a0a12b0e1c1d750938a82124c848c397095d423e31c86ab0b42081c2e2508d892212a2845c20703d142260e281e8a10f19fc27680f11f691fce84287f28f6f0d0c3764057871e1edc02b460f8c1e1bba83ec50120f9421638d88370fed420e2a186f28cd31c6c3345081810e02c283fc5050d9941f61e88d10a0f703bc7dac135022937263538dc9026a04547da8029076141e61b586f0a0ef084c2df5075843e0ce2390c7770e411eb63d687daa0e70a64193507181ea41be157802302ad41b62ef867ea0d7021c05c5069872e12b2833c7210eee09e27d3cfa70dd920460fc8810a0cb0d8c2b850638d4e140c3664fe38c223f8a830c08701651906320905f8d461bda82ec69d106a402c3e3505b8a823d7a82cc6411f95415e3008582a0a7085c829505586963db2829c3410dda4024194505181ae02da824c6150de1411e31f8fcaa087133428450338c2a151c377450f891e14dc1ee850ea06307fc7d1502f842216fa815c3df0a1d40961459017851201da808c0ef02293ffe390877704f53ed627484e7093a04527c5c6010dd93dee06f81b69ef3085c1964f658422170a7a7c6a31e7b18fc37b44c18f821f3c2604f3581aa02da22ec5eb08b9287e1c383b28da71b4c50f42f387ae0bca742c043208d32d60219048985b1b7480b4c058dae40423d2c6d70f4926ee3688f6491eb0114821484d84fe3ed2400c5791d091f4e40087d282bb1b5c0ae483d8dba3cd2417c0371f15208e01b8f7a84bb15dc12e481d819a40aa40dc69d1ffd205e0258f3c902b1b5c7a74813880a40ba408c57720491bee36986fa90171b7447a480982f632d23f5c1790fd5201e36b8c2c900b00fc81947c78aee1f1a401c60d1099098e02482628fe71b4c60247ed8db226ea3f4c0811ef11f9e0408f7e86531b5c19445838aea160a07dc03101f516462bb8590839b00cc0e6438f806a0e3a04cc02f013102560178094812f00bc04b409b805e026a086c03f0219042e01f810a821f00fc0874109807e042207fc03101fd02a601e80a8815b00f405640ab807a02aa0f1c04103c5078602081e0820300c408041e58082079207ec03101f90e8602183a08b2715dc2c947e590461fb2393c82f0e4d1eee41787f28e2b201c38a4775900e1dd23b5c8070ed51cc640387308e7b201c39e47b9900e1eea389c8130e251dce40987728e9f204c3a7474590261d123d9c8130f711e5e3d987968eb31ecc3ac47bf8fd21efa3abc7e90ead1f2e40488028f63205c40a478d902e1e321f0c7b107c11ef63d887e48f6f1ec43db47b58f621f2a3c4c7b110791dde3f387888edb1f9c3b6476f903a1ed2394c81b0edd19a640886688e4f202c33445db900a176a1f0c7bd07c108663bb821880af1ca402b47218e4e015a38bc72100ad003e38b800e8e2b1c5400747138e26003a3d6c7ad0f6620e43fb47db8aae054419386670da60ca42ec86610ba61fdc41888230fb6145a196c6d706590c9e36b832686571b5c19546ed8da21bb2289c6d50a25145e36a85168a1f1b5428745118daa144228ac6d50a2916162ba85848b0f15d42c34fa5808a3e92188c60d062140660239030920311dc48048498c16212212ac6d904a93ff602590189fd31b647fe4fd98db63fa27e5c6db1f953e860258fa09f0b011c7ec4703840e3e120f4c04903d107ae02481ea83db01240f641f1809207c21d9c04b07650ec602583b0875f012c1d743b580960ed237bc6db0e0507be02481ee8a5f1b74297452d8dba14b2299c6dd0a6514ae36e852a8a631b7429845bd8dba16f22a2c5450ded1bce36c86f2814700dc05141c78afe071a1c5c57d071502d602280b48173) (ReplayFast.packedGroup 6 0x477c5de8b2b965605dc5b451dfa3be2c5c0bd8b10a3bf05fc0c28b54a2b703748ad51dd81ba12128edc559132947662af8aa8a3af082c0ec49998df22b744cc4c2f97622eac15d8b548977309461784bb171147562bc857b00e601c42df51d38fc6403c19351d187aa19448e7c0e3091513961f6846089bb1374272867e840b08140f651cda11616828e5c20d0b19471e2a091c6a393186412751c78cfa0e4425751c581b6038c2134a0981c228228e1c60b0902036421451c181a64202410c67d1041089e2fb8227045220f28dfc48f0a2d46f60838e408f771eec376492b87c611dc49551bb87ce14aa8dcc4fd21cd46de0e48584a36b15ec35891aea36712b420e84aaa36318241a7c34f0de146be248867ea1b7143c29b90da903715dc40d51ad8266045a8d5c13502351eee3dd881e904314cc1f98820a353126427351a7875a1ac427342d38e460b4a8d2c6a921e5468e309824ca343150c37a519f871a160a879c6df21e546760eb919b86a60b1a32cc6331f9519561e883988987196c32a86590f221f3c16c84c305f213cc36651998db61abc8cbc29d0cfd465630a8354a32706f40f450a58cfa45b485283389e8f18647a3519187ce0fc41cc518f87220e2a8c6c58b0959462e0eb8613049146262488508a30f094412681cf044200b28c2c3ed1ebd42261fb81df0ffa1e5c16d45ad8b5a42242d05183a2fa04dc08b901909960bbc8bc51818b72016403b517f8916169c1da517d81e203cc8bc517b81c206da8bcc6c50cfd45de15d81cc823304648bac0f301e219fa8b9c07f01a2028c89480b120b30f8c3219058a2e303a407f50eb8bba17ac213442d8b7e43ac2e24425885a178c212516f884210342fc4a71819a29c4237516d8556089c19c516b81f60bf43d087488c9b193432585f8a2d305dc07e516781d6058c07e44638c0e170222ec45d08c54596021803f1c71458e2e1916180e214228afc0e3091945760358508a2b7105c246515981ba122a8abd14709194556084800d03c1454e1e583b4a0b70f9c82d51518cde12aa8a7c5dd0bd610a282cc61920b1453609d8508a29701d4036848aa2931b2c2e1512b80f244ac0555147880e10642fc51458a121a9433f5143894a19fa2c4c5890731450607a867ea27f03a407e513d8382076289dc58b0b890bae07d800701290b7e17582df0cfd44e6075816b01f944ae8958098a26f02040514765811a05620f1c1e30e521d923b6c76d0e9144d616a91338376078a898cad3225f1c1c56a512d80f202ac04b912b8e5a1ce2886c0fb221a042a894c07f01a202ca893c67b0cda0bda892c0832247037405151218412076288fcfd12215447629b853b12893fde01d8ff6a237126427551199fae12b23f7c7ef0b05445e06080bf1d65445603e80aa9b3b03340618d0a88e300c401a80331b3911b60fb81e480a311b40288470a1c7151c214504585c6046a50fc3c5143d1d4e0dd81cc8b9f085c7b78753065113be27785430b9e2c0a7b1c6a91015173e2e7911109de1474567895d06921a641ad89f1220e20c438c85350a822a6c30287b7142e0a7c83a45cf86924444277851d06b229342b0835b21c620c438c86df0a6a2c0c47188e7156e25744f88541153618143db8a17053e0ce42e782150d6241147b151138266046a888c35d1609443e06980b6a21b1b3c3a6510b8c7617e2884c08102b113be2778ae2a20f18b43fb5105812a440e39887468fab1c943ea506da0da1bc23eac7d509ed44060778116a1ff0a5c16c50fd820e0b6287bc2171e7543ce152867e89df3d6c27750f187ae171249fc5d9065913be49f84ee9feb0c14546c29d0591298e19f8806937b1aa47fa44ef8a1613bc2b68b0321ae435249fd0f105a2142c29a89bd06ba43f449f856714c605442a38a8c94c714d4531848f21e524fe370893f21ed43f6168850b137a1f8c80790f905360544193833b21f7185c37850f986ba29d287bc535151a144c2a383df15810d561aa86f0a1eb085c40a50f186c2293286bc30d1cb943362e686eca13f086c1265059843617e27fac30d0d992a3654685130ace3fd281cc3330cfd404e14d90d689df13bc5814dc98912144a56ccfd10bf128963c28ff1060513be2778ae28cd30d040a590cc89df26bc2778a4d0a6a24fc4ae8a2514e9173e81c833889df19a44908a4d0cd21be44de85350a9213bc53f85cf0d12285a2e7c6d1142e257456782970292123c2e7851094ff0d1c14f8f5092431c145804669949a19a44df8535124124ae31d909e8cd319a458244ef8dbe404c24886a71cba13f44dc84eb063e15ec27781148cd32934334835d125524ce3028a9a92570d8c29a893f125624cc53f49b99cba13f483e8dc88cd326f44dc866893f301fc016466986c60d7484e8a4d20b22b6487886d10a6a43d43f1900f14ea05447d586690d0227e287ac53521e724fc28850f1891e2b3a82cd09d0db641647e586ad208e179c1ae90f1092213ac33f84e701e204540398fa1095943c652684a309fe13ec33f82a1054607c408a84f10762009405c8161127e341c7328df103220b5472b83731ced26e636d89bd0d460d8c86f8317213a1bdc2f3835d149a397425185070cfe046c15081f1127e056c6f889b91cc943be053825ca1db162c2df50eb8d4a1682874c29b068242e2873c6a721b1))) (q (q (ReplayFast.packedGroup 6 0x6b609381ac9db3048c76c40578772015a90dc5df243545ae094916a8b5b19c42d6503f809640fa076c19701d901f603e92508eb315743ac516387ae458a844c69f2111438e30a90e28cd314ec33447ad8aae1eb2400c5df10014c1e31c9306a5db04a497648f7808e23da88ac3052229492e094924a8b33081c2cc52c187e24b02930c40724c148b60fa922ca2d3049c8b4512d817a44b28bbc1fd22ed4526109914889df152c27750138aae404a490c70712414a6e106929aa5eb0f2c97a458b841a162a223c3cb088d4aee1f492baa4bb082c92e513b841a44ea94cc2132531494e1e89252a52f081c94b475383ea1d4a919c5df2465488e0b292229037189c40d51178186445a6cec0cf1b39411609a904490231a5c40850e18abe4382402c12110091f1e34b87c684c7080c1314fab8dae3eaa97cc0d125f1464e1009192a12b0f1484a42558bc209527d0c3c51f414c1e35591cca60b06440c98d3ea5bb0a8c96e530382ee36ca84fc281213d43462aa90d0a6031a8c7ec52ff8aa6144a842d0850a25467614e830523394bf635985a0a03f083c80f52fb8422171294dc3d125354be603f91290c8602c297bcf390add4bd62ce83b0a0c3035c2269060a5e7178c23052f18c86117a2c5c58b03b10e3e0988722800b00141c752ef81aa42028afc65122be3d142e252ed8576040296ccdfb25b23192975c0dd082e44da974c13b22f545fe22284cd22fe1422973c6cb06fd4b9609d81b6a11f423c2dd523d831a48f2971c5dd0bda09228a0d14102014b8635384f09ecf08447b352df811e02342fc459781c21232223c597088e0ec2938c0dd24e14b76150802ca5b718642fc52d982ee358a96bc44d01ae121296ac63507c64b4e30585f8a5a320f40a9802c91ef04cc47b52cf85360b6c8169006a1571b7c85552cd85420a8c7e842618c160f8c48082612337035447a440187b6100288ac29d23351c9e3db82970e4d3d5e33786cc81db44540768f56a2bb01bc8ae471f8aee187438f52cb8a5e14c424c85709e9b1c2458147599e9a1d6441c8f68a593186421144a1894214aa961cfbb070e19fc155802c83434b0c0d052c781a64182962c4990ac614aa961c757106d4b060128029093e055c29852bf867a0c9a95ec70712b94aee04f92b98442024289fc121227d4ade09a82e3022913de36084f6a56b43041bf52b380f24aca7a2c6111e894ace05e8096a56308c42fc52afa28e028a956c3c900ed4aae1ae856ca5531914241521781ba485a944c16b00f603242869288a54f04ec952c0d9036d4a8e15d8302a2831d243d0830284a30b4435c82fe848f091c2f28250a23303dc8a040138042006c009802722313d5e7ab8108a54304ec823529f85460b222ccc59903d618dc2e1529da53246340ec529b8b16170294cc13d0d960c8294bc59d03d91d0e8fd874303654a561e583b2a5270f5c284529181b24a3e20e80a2a51b0364051528b88261212944c0c907f6025a943c07b012d4a164da928393661c144d85281842601da93fc4930a61419683280b6a4fb45d408b527b85de0bd433f527987920eba93bc6cf24eb1d740da4ed981d23b62939c07f01a2028a938c413014549be17282dd0cfd21ce249852c90e321cc4388076a4db0f4c284526b8102208a934c013003601da933c1c1055d4996008801900ed0bae39682eaa31301ac0379188a4c745d492452618882477292fc3d3088a13341d7405780860e0c02b525d8586076292dc2130b81459e0939166a4b3020c04285f8a4af13449275255806206d43ae875f0d9e1c8c00080fc8faf13e43eb8302a4a7162c1cc453f8dd614fa928c19704ae02a288ac197222948ae018922aa3df18348f7524f826e4402926c49109e1411e01b80d900ed110e221844f0bf111462b3904684d3114422b85f884c3098413485f8a49703ac15d80faa2770f4489d5249826e134408b479d824603b40c5879d0211136e26d80f3022d491e0779018a48b07ac01180b0a48711548305241892213f4256523f89161214305842a9db305ec0d6c1ad1db203f27b3c0e31ecd48f603e80a88fd71fac622816718a148ee124824f01b6028a91cc0871f7548ce2f89232a46f011c0249126978f2f245e38bfb057a2d7291ac0bf169548ce127921f049948c633c838d095948be09080e9021148b615e8752a4571c943a380fca4530344913c07f0161489601c8037049d486e2f8867b0af215fc90d8248a4470314910c07b0129487e2bc857f224148762a38398a4370b240ec521980ea07625e4cbc916be0adc5ab4bc985720aec5e44bdb97b60ae45ac5217882e028a90ac1bb1049484e909817902ce2d4a909cb5f02c62e5a908c0c5019a2c9a175c6cf05d548369068b2302ee2d7a906c1792419483e00c805b014548360be8b10a3d70f248f5520b8ea2042a904cbb502c62e6a903cbb902c62e72902c65120ed480e3229076a40330c40b48ba6a3af15e42bf91d6a3ff008405151fd972a2e4415d8b52a3f7048c08551f981963ffa8fbc66d0cf215ec2be84ed09d611141d851f58bb214528f9c5790afe08340ec51f1889a44a28f7c28f0ca547b68198f98a3d715ec2be84cd076547a620783cd0731479e30b86eea3cb0f3406e84130919478e4188f41064d47862bc857b00c2017c2df4b2b965605ec0bf8b10a3bf) (ReplayFast.packedGroup 6 0xa6c4d98147065a3eac10a89f5049a4fbc7f551238c1a0a342fb85eb07e60934891932c8d073d6c3828a9f0dba1be47a6815d06460b443d487f1234e2aec1f6860d125607243418af50af250269848368a34f403c41c8f5b0e0a43844d946838d06180c2c25013a026144a6e4d3ff0aa63722892c60d12570a3412392e304924494996415d86a605723e3c47707c618d4495845b15fa0e6c3e347b1a01e20e43d5871b091e153c3fb85d10a2d0afe27586b11f410576382870906ae2c0c382835706761a5414d8a1b05f61a14146860d12c250241888849153e0afc5738549029614e41ee832702ba1e9c3d58ad30f221ec438d849105b21b0c289810309e6152c8a884ea857f0d5c382896106760a6c24982bf253a26ca15fc68505f61c1434a87a90f4e403c805878d0f221ec441c82bf05b21b0c0e491a70ac226cc0838ad2a34f13cc1f687050d2a14cc89b824b043627d431683f70fee2bf425c91a715a5502614d89611576478c4d954079f4212b2a02c5a312b5500e3048fa8a803496441753ff8c56154c3fb53fd8c5615643fb53fb843609c211cc06d00d60c82115c22b047217e29fcd00b07ed468e10f91a2a1ff0bec87f53b7a76e4e9a9fbc21727d94fd60a589a0a3eb18d413046d58dbe0ce433d92d48a2b0a6c36a8151279e14548fa53478aca0fb49a393a8a7e703c408e53f1849a4cb49f7c3d523b94fb68039009a0121bb29f5c8f30e0a23ba9f4c5eb04e14f9e10e858a887b029c21e53d78bba453c21583cd09153d369eb8f4d16154f960ef887ea7c704e40db53e1807600dc21553d584fa4f520d8c1df0f4e1e4416b41af804e055a026c1af009a06c29efc84d27b14cbe8ba811c8fa34cbc3e853d3a7a629e29eed273049543367a08719219a401a9edc7f91f554f661ea8484a7af1ae438590d4a7ab086c8c553d38e0a29ea8fad1f506594f4692384f08c3b077c30e4b378bb2175459b8814a79f0a6c0a89368a79b0a34424528d81024a328f1c62b028e157c8f187f69fd70a1c7f553cba5be055a9b6c1510dae43d49b487a726da145a9c1c3df27054f262f6824ca78f19f49bb83f10a654c6e98c931b0a554f16306824ca787153c4cd53c182a23dc487b53bf81a602ca9deca9f157611a458153b5a76a28329bbc2a726ed4eee8948270a643086c99053b98c2e0d529dbc5eb275d4ed650b8469141d19662b18658a7671ab433f53b1858a19fa9d7c4990ac614ca962d2c50bd64e9a8edc55d158d47668ec855d23b547668ec899aa0571b7431b8f888913122481553ada75a4ebc2af8557155d4ebe574855515794eb64da89a10aa62652111c6370445026603c80bd01314c2631b9308a7570f2c274426184c221229d4c5651e79173e0a385cea74f158c7e553658c1611dc9b253a588ee4e8e1f1842682c34b7c0b053a1830631b29cfc6ad09cd4e7606988f4a73707241675399837a092a9cbc3e708514e5603685c0a7273f1c9c8c5ef0cfd3f1e1508fc6a71f4b7433f538d87da14ba4abc151028e255a9c5c611084d4e260b58c94a1fb1a8487e538787b61f2a9c2c1971ab14e0e31787ca8eeb012402585a08ea317dc12541e183c21dd43a8538180ea07aa201c60507ba100a348c1bd03d5187630e86910b2547fe03591fe97cf00a40158be6880311a4200537fa232055a9bec6910b214dee2bb86270f954de624c867ea6ef0aa401653758bb20ca29b9c64307da17e29b8c07300e217129b7c1631ce914563d3851526db175440749a9829626a2989c2a126254dae5a0825aa6d31b5c3ee87e3101e403c2eb832c980b05446025313843a4c4a4aac14702a225529b3c0250052055a551c5ff0bf62a8a9b2c3e30851058688c81609f0f182c7c353639b8232c40bb8ec69c073adc72381991bed345e701819d1a2d4d866878dfb033a3b229afc0ef256d4d760c181851d8d4d6e2188e84a6b33464702819d1dc54d5e9828e3126ab06546735305832606446a44e2b9c563b046fc819d1a1938ae9828e2b032a3392751c2d51d454d4e9a7818326a335746cc819d19914d3e64b8c39033a31829a6c16d1c914d2e10f829f069a0ce29a4c19519c5089e113882106714d1e3378532a68b36bc737816b1941102e205841f0bf14d0e35384eaa67b4964051523b82f205f4627424fa4760204127533b8bba17ac2115339a6724cec0bd933ca683351c76381911c5d3efe0128fbea67f062c75a533da67605bc723533b9ae605a46c453399d6a36bc0b18e6ea66f36e473a816b19514cd609b8116a6673b4c80c84f0a397472c2e15331840e07aa997d00b0b294cb6146932b8c1a194a994c77d0f25428e10e90a2a64f04d408b5325a08a0b22991c29b02a2123c59b90cea6430a04306824903924c7298fc3e70c16401298ec6010d0e16127e3c67d05463f1c299531b87e600b298cc49f07e214aa98bc61908554c561f38fb8a627073c0e353118c1a4c3e10f8248a61b425c8b6530b84261712984c21b0c1a17e28e4c3cb075d3f6e30683ed1fb50686316855f014e06843fb51218c324724890824ca12f008c01381588c471f0c3be8623014e096c12f864903b6425c21e529d85320cf485c525584264a72928c12724a91f5e09887d6a2af03748ab51818b6e46028a2c57b2289447e2bd911ea00b1b7c80246d38aee1b4a8afc21122bd)) (q (ReplayFast.packedGroup 6 0x73c53b86d71e922ae42ed8a9d0a8a515458345db8aea180c1ed85daa093073c7dc8a76a02b513c55c4fb98296257a12cd41103be2d0412c4fb184260c82474cd630322334a3eccd370322389232fc393095d17463ec882d0a2614442e8865f0fed1e363138fb087b35194376432587be4bfa0e7c32515e6073c82a8b06839f0d644d8895f07b22b940a4853b149e0c9457981cf143223a4580835d16121a6c2ab85a315f618943fb88311f921c6428985cb0f6d0f663c683d891d31c1c8d3478d864a2bcc2bc878d161218cc3c093150692448a3c6c32515e615e47ed8ab912be293c4d881cf1432438441a883120161c641d38a9d262a40ac31889f307ee2bea1d3c53d0c0a1eda192c34913620c945838617074e46845724325874e2b941ac8a4f06ba2c241928a9d0c06073c50c88eb11d21e340a981551f76257c29e87b70e0e4c7a3c6c3a715ca0d64527835d16121a6c1928a9d0c06073c50c868b0b02087c47588e922da0ce41ad88210cf627cc2a591070e0e20d458087f10c1a0a347ed91b72622093490c91dc874f0d64527835d16121a6c1928a9d0c06073c50c855706b627cc88388311f921c641d38b070a6e1edc4af43a78c2e1bd44af814928c10c960e78a190d16087c4af9049160e0d0c1ae8b0906b2293c14b869b074e0ce41ad814113e61c1c4d88b01051a21249888ab9039243840d08833034e1e34192837e874f0d745848359149e1a6c4af81cf1432412458383430c021b4434585810aea087c47588e90cf619f41559015055a44847dc809f0c3600b48e3839115ca0e2c29d839b0dda1c9c413848f0fe21f0c56883a715720f7c2a9843928ba248298fcb01103e3f6c41690e11571073e0e793b9160e0f6649091a6869f020401641cfa34e4c7c475860d069a23a41ec81cf15ca0d3c990c55713610d3e14f86df263e23ac306834d11d20f640e78ae5153a257c29c934b043e093c0eb8af30282518c1ee85130fbe1c6c3f888370fee18b44f9834f26422c1a98fc633161218c457d86970c6a2ae431b89f31362157c883883520160d641fb8a4e87b30f648d3c35d16110f6614f86df28c60f646e4cf5b160d0f669a588eb11d24c7c572895f069a14ec1ec857b0af20a3499691a726210f669a588eb11d24c7c5728141043e1b7c96a8fb915720f646e454658a76257aa31c6970d322bec8da8ad0a8c314d428983dd0a8e2a729bcc6dd26f1517e2af87f683c706ec0f18752a7071b5c9c1545d88ce46da28bc48f02a2145a9c1c55502a20f7c9c187a90fbe43d43338516839f073c9a5545b86821bb284fc60d213d516631a845aa8af0d6c4944ff3825a06d47f982fca8ab0d044af54539e06351c12b8ef6a36f0a348db92e2a707085c9c15369a6d2145a868c7c321a14b8e30692e30ca551463b5879ea0130d0480447d18fa21312a24c35d06c60d8453b89f32892293aa27d3a915c9513608387a4a8970ea48e6544982a23eaaa23c565288b0fb429941cf866e401412781cf1f89088e30582228fe7153c3f954438c7e116aa20c45b287f0f241d9543d87da1594295543b810e055aa1cc44b0bf112a61c684a8a86f0a349e2543589fa15aaa19d103227d4a061ea9280a8631aa4366542f86ae3fa2a16c4a721d51f8624887e0a857008c013815e887f1f0c21f521583ea48528aac74f0ee64552a14c11b022a1a9c8ba5427879e00ec02280d5203d509664481851b154f761f1847708451b0e31b821b05021b0a286c50d24451b0e9ee8270896b12d4361542381d248aa111c6df04454d760bb935ca6e71b749b94f878dba3e1a03ec0c100f9438e2f790e2a7ab0d4c9ea53fd8d324ff29d2c60b27492a8e2fe8aa2a2930f5c8a446098c120d5292ec1c124b91c9e3448726a587012c961541986265062a10c06d0b89402680490ce91bb23747718d99030a325a30ed41112ca18720d8c29b03625042a0fc5eb0a5550760838aaaa6d70f4c24247dd842e4dac53145d78fba1f8c407900f0bae0caaa0dc21726d65042a0cc20d059d505e319932c841308241bf54158536062c196518b851a0d4c85781d723164b8c401822124e24cb2a09c06b090942e614d90b88e3b1c7412f4ed38db61ab433f84f11da604dc8ba8114a8230a6c5ec510d81d24432a07c5bd281b178c37a540b843a07a29ffc387073124fe7a08fc9127d4e1e3a2913ea57f18d422f4f898dba15ec31e8f8895b318d456c5013a4e6118279fc14b257d24fe49f8516934718149c3492b8bd610aa3e3c14713451a0e1e784ae89134ffc2a9848882bb3d6c382815d0df21a5414d8f4d27d623b44b0868315ce052c79f860b12561f1c867832d1f560cf410a89f5051a286c12682491fd6073c04f841708263f5c25747c78f52403c3d8900b10722b4c9ff87f71576152c3e34f3f9eb61c144b0868315ce052c54f83dd0a723cfc80989b28d073d6c38289610df23d340ae86950d720a6c341860b1e72416c0a0854b12561fdc4188f41219e0cb47d5833d042a27d4146902b143609247f5857b0af2469e0ea847f0b8124ae305862d0c5627d455d84771fd51a0e36e8f5b0e0a258447686f927d63d340ae829b0d06183449591a70c6a0c44996847b041a01dc4d98147253a0cb47d58a1b042a27d418a937327df19ec16451a78df23d6c7a6870512c21a0c306828d02ba) (ReplayFast.packedGroup 6 0x2bec5c8828d049600dc91b85790af615fc2be8a63042e1ea480787f1201620ac3d18b0d12ce0e9c552809f08ee00b455f8ffb0226206c56b47a38d1244cc19d86790c02160c0d1838d0f4544ce5c8828d06fd2bee5c8828d15f5176e1ef85da95f744cc5c885e70bbe083457d5133a2662e4401c92370cda179c2ef85b70b7247bc329807717aa098a899c039246e2e448b4913301c204ec54e51698cda1b32899cb9123e61944891c35306fd44860ff80cb04f543e62098398a1ab15ec2be84d50765098e2bd857f04c6449a5c8cb9120933d6c58550218bbe1bc25cac3d708592e468108ffb202a19b433d85790af61b341eb83590b7e083427e896314f626d4927814705962e445ca8b5305762872810c6e1061a2b9280ac6e115c93fee893835f1f7112a629a84a89f73081c3ff4f898af215ec7aac06f00da16fa17fc2ff28a21d4a7a6c6791e7f0f3c255450d976a2c945cd80c5024e143279dc00722d13cc62bd85790b7619b44cb837e9b9303bc91c4b4186be1ffa583c66d0af215ec2dd8207160d2c261eb85be960f41fc2df4b0187a6122a57dc65315e70f543114ae59e9a024a568c3d32041079e01581e707612ae62ee92f295574ddc7aa4a9d8b6e16e403b4a7782b6055c24980232635293e7998d5908663cc250cc499237526ee356849913750cb61f6832c93e718d4025804507c63fea4cec6390d561dd24cbd07f205d16f687c8997160a152c4ce83ed0b7a2c0a4cec9af0abe2ada4cbca7521f226744cb49bb808e012c278499d935e2c142a5855f156e3d240aa815311c626ec86a4997a1f22c14567855d135d15664ce855d0ab2265a4cec99d0abe2aaa4ddc4990dba1a9c27e9241258646a24d8c6712665257e1fb8a7291f309f412542a78d6a0a9c33f4837a20e3d0c7bc47bf8146183492c47b180964ab23d2c5f70bca4f823b9c1ff23f1097e800932904bd1bd614d944c8ba7029c3d2440185323cfa1aad3751ee50966314825886a30d4437a432d8c7e1192195c54f091e1ec449f832d1062174c3fb409381263722193c3c70765073e249853283470a6434493ec8127024c52788370126293c1b081cf14ee26c44af814706820c94807882b064e2a7441c87a90efa1fc410b809303461d5c584832b124218b49e68ab9014e517c2af825b1ede097c34b81a903ee2bec13d85a30f0a2bcc3b9913326390c9e0498a4f12be073c53b83410c0a14f41d386ed14321a1c8ce8af28127073c53b895f1362051c1a0832703461efc85c87a9201e402c415809313e60d5429a88f9153a18141d386ed14321a1c579861303ae16341c683f715f6168c580832b08021aac80a48f99362073c53b895f028e024c4f98355064e15045724093a09226c44af81cf14ee0d0485c900f107220ac49090e11572024c9e68353153a0e9c50c483786be27ca414c6990aba1fda3fdc107259d1e3634e878c8fb71b742f783f3271d1e5636e93910a651d5636e84990ac61ab49c993ae86ab073c53b8217064e2b940d187571f561ea4807877d10720d5458487551572029c317825f03be2bec84e854b0ac606940838ad086ab0c9c572862d21c20d547b4477f8d2e1fda3aad43d0cde513a2edc5550a25100e10b825b16823cea193cdc928ca26c40e78a770806286419f829902a2176c40f8f61064d176e0e78a7702a2100c50c833f0d12068c38d86ed0b9618142fe8513153a2c042aa85da8cc3198c32b865d0cca26ea2edd3cd1571100e4af853b039e29dc0a5834106a61b8428589b102b639fc2a48f4715e6180434386ed103e3d843ed944916110c9610b8328812724843068feb07aa119c10d863712be0a340e78a77213e092404980dd041a188c2ed8ae5029614ec49081a30f7e1c6c1928ab9279a100c54e46238af615e42e045db8dba50021ecc48f26d90d562ae8ab91e962b42195c7071611068e1ec8b070656248458481a306c2293a0d1c1cf14ee19844f9821706560f6458389211612176c19d835516021fec3ca877f0f560fdc57d86ab0c7242742a589b128922b94a27856315722b44053862304b61a84083875504e60b6447c81a28cc30cac1ec8b07124241222edc3d9160e0cac4908b090bb60d8c4f945db86aa1eac0e78bd914ed0f669dc895f0f56073c53b8a19253a26c21aac1cf14ee0a6c527835506c22c221aac1cf14ee0a6450c866106562c0441b861f0fee24842a58b0706aa44842f185bd15c90cae41481cf14ee176c7c48ae522462bcc8db8b0727aa286414c833f0d120cac2e683d886571eac0e78a771f720caa8dbc3571ed9469e3018687234314dc37651239f122b9441481cf14ee3d6c583895f0c021a1c29d945aa0930d8c5844f898bb618dc306821b265a0f547c49373279a15ec2bc85c1041a081c3614f898bb618dc99683d5043618341438829209240ac7c485790b82083410393bb0495412654e91dd049a3d741a98b0714320e9c4af45db8f56073c53b89f30bb6293c7d589b1028e257a2edc8370f56073c53b8361161218b42ed8ae5224241247bc51218cc24c843fb45db839e29dc2ed82950532286418283530591176e146860d039e29dc1b08b090c5a085c41b87ab1ef22f640a0833b0bb62bec37d854b092614cc2fb85eb07da0f9c9f845db86c22c2441b85a315e6176c56886990fee15744d845db8676)))) (q (q (q (ReplayFast.packedGroup 6 0x179c2f8857b04262bcc1ea8143061a3dac0e58f9b10a6211c5ee81df10810b9e06e80d705ce2c92102c20512ae06ae0d582e102ee05ec59292eb182d08160d5804f0d9e08145928037010208dc11d8bcb180e0af41be8bb5024e03ec07380e91f76011c5bf42e7969201e404a420585ce0814027837d176a049c17542e7818a255a11ac2672101081615891d717960af423641ab840a2ed4027872d173606ac592816b046a0df45f64235818e4882102cb9b03562c94027872d244506ae5cd80eb040a0b8402786cf046a2ed4904812701f60ac48eb8bcb05ce06ac0fd905317d90b9e170867301ba00dc60a83e1077a04d460882131f01081602082e7040a2f7211ac2350e4e03ac02786cf02da03ec15882bd23ae2f2a11ac13905c2037401b804f0ece04ac0908c1516fe0f4c7c888f717ba082c5e58379245a301a0d5cb9b01d6013c3678bb52412049c07d82b123ae2f2c15e8c0703560ddc5f641ab976a049c5cd803101961c8c39d81ab169248f412b823517b906ae0188bb5024e032c5cd920905c247c460c818f03550b860278767006208d45ee8041073a0dc45f681f706e62ed4093874d04a6095c5a4922908e60dcc11a8bdd06e22fb40fb804105c200c4286447386e22fb411a8bdd006201040278767073a07dc1b98bb5024e304c170874d04ae2d2412986490e461f14835842f08e51d36609864905c2419a393c379180d11b61bb8c06873b304c06780c917da2c9411d8237180e48b45e542e1876e11b2027c04f046b0b84102404f97ba08d45bf8121009e00c402087270e2e0dc41ce8bec8e4f0edc23683e10ce7084c3658af287c30edc336867b0ce615ec60a83bd23ee0f82236c5790af611b46094235846a0dc45f64235846a0e760658726846b2f740fb823500821e0c018839d0e9a1c5a1cec5790af60edc1ce474d824e1c9e1b98bb4846b04d411a8bdd008200c42bc857b04a60dc45f681f704ae2d2408a8021016201bc05d80d301ae2ed460981270e2e11b61e18c150d96496a1ced20304f108d6171839c809f013c0fa81f717962fb411a823712d62c921cec2d117ba01043b8874d006219b433d86730af62dfc09080e9245e0434259837117da07dc4cb8c190e4e01bc05d88b3207e1c5c5a48c1104ae0e7423647278e4e0dcc5a48191176922ce336867b0ce615ec03780bb01ae40fc45987168e4f0dcc5da80cb03161c5c5cd90611826490c3934997896615ec2be84b9097e3054a1f8c1085cf010401f8bdd05ce2dfa4b5cc0703061d740da895786fa2ed2496cbcb05f219ec5b082cb057628021bdc21101be15e42ef857b0c4640bc8c0837b0de122de1ba8bb49167304c393c3bb18211c7e133807f017602c2389d0d51821161633d82350592487a2b9c37b180d0f8681f8c10870b02fc0658b4283ab07547dc4219840e2bca0eac35f1269072e1868204828715e42bd806914461702089c1430316063459a400f8226294c007836d1259072633685790af6265a0a2c57b0afe080c0f6400f925a003c1a98a1c82872dcc0cb8b3c801f27f408985e70be2003c49a8270801f24b47ad89fd12d6255c0ea8141067617c42b985790bbe15ec1ad8a8514e622dc4598a7d1286263c36886890d3e18040a48145028629bc80185350dda1c9c413881f0fe216142c181c903960e141258713001e49cc894821907ea212421783e10e3e2a024b5c957056247cc4968b3923fa0cc453d4957856217c42f389fd1f363d6c496833b1672044c2ef857f0afa0c8c8f9893511f209c401b927300fe44a4052802d279a2b948ea8b0b0d12255c86791fd0f521eac0ad87f10eae39747ad8b0b0cf215e42a0905b095e152c1c6896b20ae26da4b5c1a5020e2b524abc1130cf219ec0a0892512d603e2492c95713522492511c5790bbe15ec03380590b7d27f60ea89f693871e2438649358af615fc10381ec925b24b459c867b059228741588b3917f647cc5e4492d94460754810892d06b625bc5148a0b068224d24b7c96f06860cf4542496f92de0cfc4a1492d93fa270c1a1892c94472ce49f7496b9e92046a0eac57b0afe044c12981f1167217c42ef91bb1e6207541a4837f049a03649728b3917ae2f6c33686cd17c61b0485b8a2683ab3cc48dd81df069215ec1298b390be219ec2ef86f106fe0ce458791c112d607545f582571689075659c867b0af60d0c51182c703aa486a798c36d06ea2ce41468f30a377044c8dbc25306d1467e3788ae4a33b19e425551338af215f48f442058af615fc10251158af615f41d985610761414e2bc857b07aa481259ccb391ff717c42ef831706e20dac8f982489f5b084c33685790af641dc3c387a2967315ec2bc85bb04262bcc2f385df1671044e7ad8112930326046d1c17702ca2d4a5c8c21315e52dbe10886228227044c1098b910bce177c1868af316730dc43294b0da3ae092257dc5f10bbe3eb256bc06f08fe028a552c5790af6084c5524abfa3660e62552c3d10b8128865b78b3903222e324c0cda316a9044e089837502262e442f385df0ca603847fd8967826606da089d13315f6044c4b3911506b2282c2bc8a210d0e180449a833b0cf20d7c4e18981042e051c19490530f5214d43f8919f095d259e88a8a2882270d645858b910bce4cb4089835f13ed1e8e2f385df0ca5044e53d85f10bbe) (ReplayFast.packedGroup 6 0x4b945f9438f877a0e3a39bc57907a215ec2df9077205e08345f48bc525da2d6a395c5790af615f45dc83cd069e0e6458b83f500f202f404b872b0e6e02b41298fb9175a095c5d787438ca240ba29cc0ff0a711c9e33c85790afa3cfc1cc4713840e09c229cc5ef0736179c052846708be251a1f0c6530b7503fe00080ff0a722e3438983e1177a05bc5aa43e1894e0f82389c981162d14e607f87130a720dbc393816d02d62c8a393cb1102e22d7a29ccb1316a6060c29c458581c2161238bc13b23391c4e00085790afa1c4c20e8fdd07311c4e06c8585a5ca46722b9caaf0a762aea29cc36f172d12de366846d8bce15e42ef857b0b762dbc329434f8af215f41e690f881ff029400085e70bde15ec07f834f096e020493884611f42143433684b705ce19e42bd80010bce17bc052808124e211847d084f108da3d6c2b985850e2614e437b800e8e272db40c3836f181914e637c80010cf217bc29585388b0b30c461084bf170d15ce2f385ef014a118433c852b154e2ab429d8c31170e06744c944b7800217bc33c85790bbe15f425b8f4d073212ac97484288a73003c33686790af63e842788998896f029400085e70bde15ec89984611f4212dc286c2eb097730ac2198c24896f0004253857b1f4219e433684e708e62aa425d850d096e12e45c0450d983e12fc5c24473826644021a7c0ff014a000433685e70bde19e42bd8bc116aa0edc2308bb91f4210d45db834f094e2eec27384b7155111b62bc857d0102107485f928e869f15ec7d08b55178217bc33c852b177a06141a78b1685cf011c173434f8cda19e41a788c709e20b9e07782e6876f15e42be83cd22660e645de8413076d03fe00086790af215f407f83cd22660e64255841325d22d545de83b7830a2c5a07fc0010cf215e42bd857d01fe0edc7d083c5143e47ac1cc85672366438c336837506e621243668ae4876f02942f385ef0cf215e42be845f1fba0e641db839d026603bc08a84ab0a3a41041b2856e876f19b433c85790afa3f741cc839d09da12ac28e856a873b17bc2ef84a702760e721bcc0df0cda08445b7878700ba06da07fc03d000217bc2bc85df0afa2d545dc80c306f20f3c25391eb24ae0e645de8f95176e2dcc1fa8429030e10cc09080e9176608ec5d780ff0f8a11ba07fc0310af215fc3a2872301fe07cc0fd82b103b22eaa1bccb55014a00042f385ef0cf215e42be83b708be0f141cc84ab2366410458b818306f10ede00083b707c319e42bc857d07a22afa1dbcbb90af600047d08bb708662d542bc857d162e060c0c28bbd07a248745598abb0c021a1c3f786ec873b4a94214437986622eca1a7caa9155e15444ca42eb886a10dc60e42e1808a27e2000c00116c109460c082198dd625820e6c70512c1072e88e89610a722a7a07dc57b0afa0c9a027c0d3036d003606c93e28003003400081cb176a05e4603817b182e03ec5f680cb009e2ff490481cd164a04a419887e92082039c0778c1916fe064c4cb8742840704ec25641cb839a2c9406c804f17fa19b433d85790afe43040db81cb06de04cc09d8bdd05922dfc8938c150d9a076416a86c112590736006800102ee060c5da836f180d072e2bd857f168207b207dc00d000203ec5928177030615cc5da40fb86ea00340008bb502f208ec603400d809e2ff40ff81fd17da16145e540018396304c0278bfd025200045bf80e9039a2c9410180fb0e8e00343b580cf073a2fb45ee82630289080e0278bfd05760ae45e5823f180d07360008b7f01d2072c609804f17fa04a4064800d06f203ea006c0e9007e304c0278bfd025200c42bd857d0e821d1c3a58725076e0eec60883b30966043416882d5126a2f72000c1cb1826013c5fe812900620864101874704a200045a4803d0e2e1d9c1708bcb057603ec00681cc85cf15fc2be8037069d0b860e58c1304a200c410c804f17fa04a40008b49007a1c5c39682030e8e011c2bf857d007247cc15880fb01ce001c075802d1736020404a8b248003080c3a38047009e2ff40948001179600e46e48b9b01d603ec15891f28003080c3a381cb1826094410c804f17fa04a401882bb01f60004006882484cb099c9774251819e033445b8bec8407072c609876b04a2033c061839d17da2d245ee820304ca1ffa128c0310396304c10c804f17fa04a4392804117ba00040278bfd0af209447cf8bcb0576210a128c67b0af60ac4165916b05a23dda10cc3b707860eec3898c148397013c10c867b05920b9c0e58b9b01d6013c5fe8219056219ec165812901f61b3c3ae858517da032c0da4219a3e62f2c0e58b9b01d6013c5fe812905d603ec3a487a10e8e1dac170875317ba0864128893485d7013c1758bfc86f30ac4175c2bb23e62f2a0e5c04f0cf6081417582cb039648ca1bbc5f10bbe092a175d1f3009e19ec16481cb83960b9e1b78bb4840b19e410241cb809e2ff409481cb0196031405f8bed164a2d242c28037047601148308dc9178e30645bf899703264432170c5790af607cc0ff8bed0ca20f542df41cb809e2ff409481cb0369081697584ae8397013c5fe8129006215e42bd875d0ebe1b3c7f881ab179616145f681ff23e60ac407d830300021ae439183b71f3906ae3ae86cf25d9050e1a991f2809f013c39682e1040a2fb41b98bb50356032c17385df20f2)) (q (ReplayFast.packedGroup 6 0x14e0298001096e129c0568051024e00c41e785790af609dc2dd85bf09fa2c1c0f9820d143e0e3c0d581b302f6300c5e88be518420aec1dd9214836702b40288127036a49443ae83bb0d9e07520d5c051000212dc25380ad09ea30045e781ab036509de0a287a283ab014400084b7094e02b46108bcd17fe05ec97641b380a602b40288127000212dc25384f50369014e0a280ad019a032c5f84051828a000425b84a70e4e0fd41e780ad0af215ec5ad80cb00a63e8450f91eb21aa10bc27e8b6d16a2064c09185bb0c8a11dc5b281b30ec20142029c0ad000212dc2ef84a70e4e17bc5b181d50852014c25d82e716a2048c04083f5028a2d6c0658b6507760bac23a87b50ec61f243bb81b303222ccc06880b104a609da029c001096e129c39383f5015a05145ad80cb16c607545b283bb05d611d43da87630f921ddc2ef85ef085201340da8053024609e45a8825305ce2d4c0c6922916650bae0a2864916b507560568145000212dc5ad80cb094e1c9c1fa834f16562c443398b5d025a06d43ae872d0135051600084b7094e1c9c1e785ef0bbe05143288428835b03148b391030e25051611d814481d703ac0c681ac828b036c11b8001069e13e425b83cf015a00ec2f385ef0cf60b340a281d5284e407c1be80470096117c175871717022cd45bb8b7d08660af44454717815a049c93b913e85d702b41be8001096e129c6148b4b1706064476c41d5800202b406d834f03aa0df4169c07f04c7099c05841d5828a13e40568127046e2f1c93b8100828b000425b823703aa036c1a784f9079e02b401d8b65019a0514023813721aa407c03b8b6316ba07cc02183bb025a0b4a0a2c0ad00020d3c5b280cd046e2d5c27c8b5105d6098c5e38b5d028a07f45ac82d51fe50bae0568123000212dc1a78b65094e036c27c872707ea0f3c01d9427203e2ccc025819116c60eec17544f9800212dc25380ad165608ec27c8b6903022d7a27cc001096e129c056817b02f2302225dc001096e129c27c80ac896f02b400085790afa467489983d107320fd420e872b042212dc38b84bb16ce05dc59444b78002467489983d10af615e4395902f096e2dbc01d885112611cae00083d1233a44cc2bc857b0e561e8c83b472b8002467489983d1096d1c5e593817716c912de33684b68e270594943458582c603ac915453f8d82024a27cc4f90a732e8c0b18b6889f305a40bd8b5289eb30a40bd8b6488df0f0c237902709e912ee2bc857b0c4616fc35c864510390ede21988c6873b032c0628b1e871f010c0208bde86fb033491a42eb96662d8c5b2843314e10756018803316ad02b6056800103aa2cf417591330cf212ac1a783cd0ca22c5c5d780c70af215f41cc83f50ce62d545d883b70252026c397874502020ac48f98c2e85d7011401d85ef0af2177c2bd857f0afa2ee41be83d108da0bac1cc91ed09fa141c36584a7143e2ec45aa8429176e3e5409480d100fe010c8c08077005a40bc0f980e7175e033c915437d977201142f785790bbe15ec2be83d108da0e648f682eb094e13f428386cb16aa2ef42148a1f176200c40c380d1176e3e540948bb32302010c11f823b160e2eac6178baf175a033c90a42eb8af215f41e8839907ea11b435c91ed1772011433685e70bbe15ec5dd86cd078641dc322865301aa46748c0841d023e2c5c27c80c920510756000866d0bce15e42ef857b05d607541e8846d0d9a41dc1be865285d70e74253858481ff1c1c52840ad800203fc056838f000207542bd842f1f420bac25d8679073a12ac33685790afa3f741cc91b30a8215ac276836f026606dc06f85df0be209321cec5790afa0f3c1ce839883ab07540004531978e21121c7c57b085e3e842bc857d176e10cc21b8bb917820f34899834f07322c5c1fa92b30e5e1d142f7867916aa12ac89f8b7309a2495c298856a815b03fc00080ad071e2edc29c85790afa0f141cc857b143e3e8405285e70bde19e423091eb09c22dcc8d983f5162e4acc397938716a914e62bc857d176e0f141cc83f50af63e84025803b22660d3c2228bbd162e2f04959912d0336067439a8b8d16e61ef40778a77066214fc5d9438f80020754000803b0af215ec1e8838f0096287c86085c11f5a39721c7c5ef0bce029422f857900020f4401d866d0af6212c1c785c11f5a203400083d10af215ec2df884b0bce177c7fb80df0ca50e3e05285e70be208441038bef17be09c412b8926815b03fc0008539015a1caa1bcc121284502b61cd83d1015a02f40608379069e194458f40ad8af215f41e8839907ea0e6c056872f256607541bcc5790afa0f441cc80a50bce17bc22f8b27083a1c5c42590470422081c3898bf104ae2f82056c39b014a0e3c1bc80ad00f21c4c0ead1330b0902b6052839b06f20e3c2bc857d07a20e641fa80ad0e7e1ce43bb872d012e1c4c1a78b1f0e6e191413c81d503ee2c7239bc7450af20f442bd85bf20ee08345908b1b25da2c42389c5790afa0f441cc85e70bde17c422f8b27083a212c38b89270e26411a1bcc3d100760de21c7c3d10076094c7dc838f17c2095c1bc8bf0871f094c7dc83d1069e19441c7802f163a095c58f46518af215ec3a1438f8ca203841298fb9007a2f4c1b98bd703fe0e3c9728be28ca303843a2803d04ae1cdc328874906e62fa23a4c1f9071e) (ReplayFast.packedGroup 6 0x12c0228edd1a3610cc76b41e78ade23cc0f3886511e6235446384e30e4e479c47747278096011402387050e0e40ec47588e70c16169c7f58dfd11be21fc46680a71f85138e0258045149d116642484770c160f8c31a857d0af6000494a838d08be4e948e28281244d09860088849042211dc31a83e31202116c13080d507963e0433c866d0c46140c5ea84ea88a70bbc33f4241845e090422941b3837606ca229c45908a617e226dc4d121950b7e09a84db05be045408d84e322e91c7e2158429079a035c24543a1853a0e8238bc0111ed502ce80d80b70166122c24280890c6e4b4a389c01125010e8635a91ae81d73f7428440ab817e03aa005c73d0f7202ac00583a08ce704a415d82fc8ca349c490b84b08c2f020428e81588b3f12443538b2c8b231b7c14f91b48ad316442b484388aa700447ab8213214113e628381b689772c2c29e896280fb1d4c811807c890f03040638c3e88af1864110809f049510c62348a588737185c0f5c247049a068e0df81d880d3004480b403b80223d9a01cc011008e224201bc3f712ca5042008c011006e00e401d8069215e0d4c1678803062e4c2a031cc5f002b064461b401183d621f400888bd00c601a41cd80150916223422b829708620d740d18f5b006e00ec212853511da22342fe88a3016b1a2405a44758ff2298a22bc8fb086102d619f93f6802300441cd88c48023004427c4017814e041c676401180c601a400a839b07ea121c00881eb016a223401c801708ae348466c82bd0576350c1b58d3a88af029c4314017802a11a400b80a710d1005e00a8f5b08d2240c302888d0d121b44317801100c607ac1cd80b50076005c4558299067e085c53193ed0f520fe45a389a2887b17dc213439b88ae23c40d1888d1eb623b41ae80590d460d847a793a90a96225c451884f11a60a5c33441b18aa20f620d1c01511c5019e350936c80cb123c28a40598e16024a00ac0151eb6016200ac015002f0d742184015802a11d446c4015911a154c19d8f5b002a01940338361002e226a033c01500ca22342a98457116a085c7ad84571212180419d80370072183414688570496068c7ad8457121214d429e87a51181019622b81eb110e0d8443b4015911a1a2c2c0855306763d6c22b81eb00ca018c01b8015007200ec033806905a20a5c0d88887110621e431986010c1a4cb4146824b0b820854983909d22fe12ec9f641b185a222342a9833b1eb6115c0d88907002e24120d8c45711e21a5417d82d11eb607ac00a86330b3e22bca0881b10f5223f43e186ab239a4274996839b0a96119c222886d119218bc21e459f85a2005e30086330d1616040f58063006e005400b80390076019c034860d265a0a34233824b0b8208542fb86ab239a427422283af274e48fc29a86ed0346209c42e889f21a222822a9c0370072200a2a7c17702c631c212cc21704b110c622b88f081f703ec6a68d4f0862352a22bcf5b08ae23b227cc1eb10f912de1fe8f0688af13e437084b70dc20166306805883d7115c5bc81eb11da13e638388e286f300fc1bc44f58a9e436a25dc535096112de049870511d911d601c803b0c0e163213cc2790855115e1b188f0878b3654649816b1ca50e760cd81971c0d0e3e68d819919c10e1674c82bd1d710e0e33e84ae86fb19bc257437b8cfa12b21a7c1510657474c28842eb820e130a170cd9727123952169c619049509e61f1848a84ef31446c681651aed08d60968db6840b1ab488d42038d6a0a749bc41eb86ae086c30b922483cf079c2ab855f1185079e42f855310c106d60da80411c3245943068613040e0f2c2ce85be83ab0f149ff41b5807a33cc0208e1904da06d403680411c3245940ea859d03dd075601e8cf3036a01b403780411c3245945c58b8903aa09a40f381eb0b3e022c05c41d5836a010470c806d22ca070c2ce81ea836b459401e8cf31716010470c81b503aa2e2422b88f483ab02d401280230112022c2cf9381076106d601e8cf3008209b470c41b3a2ee1db492541ab84ae09d2080c2a901f103ee07d8f2d08663caa07dc437086a3ca2061c0fb0001013602680bb00020e3433c92e509590136080804d017606d406186790cf603e4026810103662cf406081aa818700040268101018607545dc40fb871a03ea061c04d0176030c0678b3d046a2eba0f0c00103ab0e3410241b59772030c0678b3d05a62eba0d9c0370afe15f41704101828a040405e80c903662d2c022804d177204ec0638bf107ae0dea0d9c0bb25ca0404063804d0357025c5d74145a4620002080c04d162e0404000838d0cf2080a080c04d162e02ec0db404d8202013404b921082030404026871f06f9040604b804c81f719e425740ad8d360a6c195409787aa1942029c383074101460f08108809b032c0668385073a2fc403f804d242e2fd2026c0cb073a0e140228097019a2fc40288053006e01fc7dd80e723e201345fb409782f62d6a029c193225211345fb404d809a1d6c3a591fb096612fc07d8bee80a32d6c5bd82e723e22e4c5fb8163031e459c367875d009900060568001096e129c029834f165605141ce8051024e06ac93a80ad000212dc2538b2b028a0e7402881270e4e0fd4367809702022c8415882bb23e62c6a0d5c4b70ce6014a04bc72d0d9e3cec04b4053896e000402986cb1549))) (q (q (ReplayFast.packedGroup 6 0xee4005c43700150bfe17f839d071d0bfe67a8ddb033a395a0fccc85188e31846448c8302420b540fc82bb05fd29de61d8ccf02d633e2538cc991b4e05ac7334a4fa4fe50d2520d4330129079e6e68dc703ce3692513ce831cc2079c744407d9b4a36b46cf8cd91afa01f46b44a23872200b2133c1df0ab60e7c1334a018b760f2c7d091ca93fb0f3424640ad82a202b23c9c0e10e25144624785510a2117662bc86130bf110fe24884fb0959099e053862f2002097c3c985d9087d004602280108263099c79a412b825604bc0988d8a93f317a42f9845e937717bc2f3845e936f008405849b181ba0f3494549a981de4c9a4d1d175235922868c982071141267e52682fb01250e760c6839c933333e472381911bc1265e94e8f431051234e01188d2932707140f6498f92d64b5c76d818b1d1d25ae0818881031606446824965935a2ad42aa8ae092af345475382571d6524b670f8e371c6a35a4065892c926333ac6628ce9125b010c1dc8584924f052c4c44909924a263a483ccab07f63c62482ceef05763c62481c16902c63762480c493095d23f62a18fa90bc649fa47dcf57095923de34d86970d322902478c6a3118123b606a807691d744640af48e391b624749fa898691b7236c49e814914cd236e0a38151129d230646089b515aa154457448d991b2330c62e816f1901236646c8e95030a360a46cc16b02e63762469c021055d2336024820700ed057e84d815e91931a6c84248c5830605f46cc48c3a48207542cf48c19182476c4d048c18aae4f0a45ec945116f11a44a348b59966370c0bb8ec88fc31a9c3f048b394ea10c62188a5485af1a6c16b48af95ba267a455c3b91ffd079e1dc81e688b337c40c88d0684d709ac80d85f884c3098422c91f4902b077c31482170536412c40a47db87e21f6a2cac183191112fe96784bf0b29108e03990ba856b083410982ca84ff108c32940af815e09fc9fd42b385660ad46e146838d0612aa454c4fd01251ace35a86b3143d228e10d940a841f083c10582469143002416382a103d108c606e82310e77496495740a9867245b433d82ad10c101462bc867e80130a74163400783ee455439d80a9000e0024028489f87da3d2c2b092eb2025226e34d86a709fa397424882f905b2040c369477f90921522348c6250efd0c3e434830f101908061008690912f0f54246424f869a093a2cdc59b1eed22461f2838a911b1ed41c5479d85aa1e72127c1d71e8e087c309824f2695222e35186cc910f074c8c848838102055a43cc55d020e3f4c43c487d8e2e397243cc55d1ed121de12b8cca898315947a744398d3a0e7c313854d07be123c260843890db072c573401180222b42434c01115391d5600887548fb700443ed47b180221ec2431c011155521860088ad8844f0044113485f80224dda42ec011278d215e0088fc6909f004447b484b80224b32421c01125b920f600892d0904b004485348218022429240ec01110412006008911e8fff004480247f9802220023f9c01120691fbe0089024861f004418747c9802230b2148c01105211f160088f368f8700447e847bd80223f123dcc0111f811ed60088fd68f4b00447dd47a3802220f2179c01105e51e860088f80805b00440164077802201da361c62d0d8512de3d084b71e160fec78444b787fe12da3d0cca1193e0fe464e478d8ce21b323c3c36f06ea0dcc7a890b7059e19c415190d9027608342db860d0f0e49940ab47878022016c06c9367230d1d9e0ef87668f0707dc0ff8ef28eeb07dc0ff8d268ee30934110821f02ad1db63438f8a8ed71b6c9d947678f1a3ef49fe47638aea1a2c14b82928ec319e43378675265d1d7e0a887ad0dd61b0a3aec5ed265903ae09d80ea835703040d540b5853202d23adc67d13611b0e34c87f2854f183436140ab82c602aa0fac57f054d078e0fa81e28ea715447f640538772014a131c0d504c508162b18204865b1594196470989221c220dac03f03691d362b189ba8e970a341a493108e931b5c9914743a5be3e3a39fc5eb27ad1cf61ea915e80af00d402b473980220f5c10888a88017067409080e9097e002c9054721a1e64dfa143c011072e125c7eb8fc1013e10aa00fc0450096007c22e82870ada0fb422f86350e42239a39ac14706491c8600f88f3050e012c022845d0ada108c7d486fb8e0e23ba2c0c18d19e10a1e390801f1e9623cc022804b084611742a588d5117e1cf4473863508be0a1c29b8738850f1cd446f83dd10ca0a1c43f86fb10623f242c08512850f17dc1438f9a8e7b011402584230e0e1ce637788ee8e6b1ac43ba4721803e23cc4f984910e121cd22c0c14910a1138e24884fd0955108e2ee85e308bd007e00f88f283cf07dc39081aa803f079c46384e30ae21264211801f11b61c242c080928e13012c02384fd0d4e13b22c0c7050c1e23ba00fc01f00c216041cc909909fa024c38488e70e0a500c47744238932231c31588650abe012c023842309da1ad435386b11132024c46f815d1ed220d480583f7114a0d6c43f442389fa108c39ac0930e12239a211c3e71e72138c36e801b0032182c211838d0002131c19a815689c721942af805d00b6138c39a81b70e4d1cd62af80450e6a355482d88bf07fa483c62047378096011c24c92e08e6b012c02381910e5738e42198e3c8e4f) (ReplayFast.packedGroup 6 0x1e0c75d8957176a09d2440cb930862051c5d640ed8a9e29dc6fb80ed1c8d06ce32481b28b03300c4b5858111012ec63249338975b19244cc405196b23b346c98bad06f1007603b92690b7e00741578050944f2ec40938163144e340a61dce6d1b5a058c7594c379ba632f40b58e8e9797124ca224b819d2a062c7204aa79796128c2538aa70cfd21ee0bd818102d235da3e1d09710f605643e18b8098633a3c0c58e3a97e730c45f98c4d02fa36a2618ceaf190e060c6c44c2f892650f2616cca11e0605c47374c2b9d1a064c6f44c299c763c5c77d8d53000f04940034bf382ee05e464d443d8bca10f21f4c3e901212fbe5f78bf31962059473f4bef82ce06045f74c1d9f4a14ca5ddcbbb183a05fc0bd8c4c97fb056c13b454f97fa153c0b28c4c984b245c23489149843168498381c51ef9307e60f8c2118ae05946be4c2182c605dc63d4c1f9ca232440b58d92978b2f1466d4c1d994205dc6d74c198bbe17bc2154c17894e453a511c7b9144622325e5c0c31795072e0e5894e982b21b47478f2302e232f2547c51d0a9121b6436853d0a762a3a3d2c67b0cf21e92609c16d1ca930460b78e50981b210c1644c099e66064c71d4c0785920b3c33d8bb6972726442348994800f0b540034b21977230bc5c9403f807e2c82602c2a10595300e4b58dee836736bc7728e6f1dfe06cc7784b5796ae064c0c58e7084f309e42124aad9b2e325475f8edb1caa3b3c76a812900862ab2235c46b13292ffe4048d8102ca316a53ec13d06411fae09b8bd684ef1fac13b8a7d274235ba5fec54f1ae52fee63981771ae92fde6bd80571af12fd60b1816518a631546278b13189901ee5fa8bf717f205ac03d913897f3391c7268e491626393a5fbcd891b22362c5898d8e97eb32346478c89190e2c4e0ff8056962301d48b0498193022c5c6d18b1102c62c4a5f9c17f02d231d25f8c6132395032610880c897df05f463f4bed992a05c472a4beb98d205dc6b54be9925e258419f893c97cf32440c28eda97cb47ac4dd4be387c64c5a5efcc5702fe374a5eec17702f632e25ddceb5177636225edc22d047a17e25ebc6db022e432c357917497a74b240514bd19b7a058c73d4bcf8bc6434a5cdc5dd279106265e88b9b179e311c0c48d9697a32f440be81790302316a5e8d36302f605fc6284bcf830e4d7464a4b9b99164d746c6412382462e6a5e6c6db22324f2a1dac3c9076908be11790b29797450c2124bc98c3210a25e2c17702f630fa5ddc185190d2ede12192b08ea3178c3a841e783ce33621ccc4a516ee0e62446c88d00590e161c28d851b160adc6c642bd976e0af46de82bb1dd12ed65da8d92886f3b7468a84371da12ede15e82b9056e367a5dacebb05763a725b1cb631b2516160938584857b3b9c6da82bd1e1d2ec60218041007a34aa5d7c3d71fdd2e1e0188035005e314a05fc0bf170d2eb675d81fd1d392c860218b2096e702ec5b980bc975713348ae8f8297470eec1df8e32973723b46ae81251b152e4e32293b480e30f5c2e2908f00e22dfa5c5c3b3288502fe06580be83c70b540f14b87817e033c0638c90970b00c4019802f189109e61e982789703021c2304b7f8792410a5bec4cd0b412d065a08d1496d32da46f54b7b96ee0ec25bcc1ff03ee3a923d2c0f90f492dde2be8be696e711342454b6fa2ce44fc6f54b5d96ba062c0c78e3c96d3398489a8e5a96cf33fc0c88de696c73a9c75d8e5103663a725b0c19519bd2d7e23083eb88ba0fac1d94b5d9d22064c6f54b53807e2d4a5adce3703163a2259cc0cb16712d664968b3896af37840c78e228247049c09141fb83f607fc74c492d819e24b2593c1fd05762c9a5a9c0430082385200ac18b00292d1601f8b4496972d2c70482bd1c492d4615d8df2870b0e1415c82bb1d352d2e15c82bb1c152d2670e83fb1c3d025661d8c63032e31c203cd221012a01e467c4b479332062c0554a2580b227d21e8c3d103aa10b2062c0c514492d1601e8ce0846b04ac11a4b4380b226ca476c129024e04846fc40c9808a23b2062c0c5031a062c66240c59aba065c66440bf817e03140668c9e817f321c0648eb2817b02fc68580bd190d2d06700819d1db92cf60c881931a69048e09681231ac12ce688b8d9d1a612cd66d88ccf086e36aa599cd0b1bee067475b40bf818a02fc61d40ab9abe37dc0558ce28e931a843a448f791ee1fda596c3d1070e07542d283b080f701ec882427984f21232595cd931ad2064466c4a419b6a329c69d8a411c4d2ca66b08d8b03223342593c129228128966638d6f0322356a13aca2504e924b60608d1486f30de47008deb024e24b2592cd03164706446f54b21807a33aa58fc0c1018e30e2074c0e902190e261c484ae948301e45204b1d832a06446b649fd832231aa3b7c0d713f9001601a83030f361e7c3b780050e492c6e06e848c961f456c8f283d309592b763228ae495b3182c9ee4ad18792135455fc1370a112ace36e85f30bc21b642a484a714112abe33a866b026604ec2754aad877e4a22555c6db0dba15b2553c5df0bde109a552c1fd254521e634c88788fd709dc0be87ea953b1ac42764a8587ba3012540cd0f1c96065c6fd4a7d82da05c4623427797f209da003c257000d114e2658452873b0bfc1ce818b031e33ca1c7cc5f18f2311461b8c771902)) (q (ReplayFast.packedGroup 6 0x1cc404d81f9002a238c62f4379921e244c4888923121a11d448f40ed82460fd44c0822f1e8a2e540f980ed0f060de4062840f00f61dd4447817700ae31e2440c0cb16e51e0e09183f50f0620242078bf517ee05dc63c805718ed202640482e102d205fc6224783912644ac0fc40cb81962c7a13cc5e50be2450c33f84a304f11ca67a882cf06fe19ec1154079802e3ce42b580790e511d064ab891c8e530d8c283850507c618fc1d486612452117c025893125cd19861f181e487530f8c31f86db0c320794914823317ca17e20f2c619179201f6253842680f3141c28286b90dfe005c79c856b07c618fc1fa86db0c8a06dc860837506e60d7448d836106de016c05d80d901a62a9c22f87030cc2163c2d283a911de44f403e892d11c6220489f87410e8e1ca439880790c921e0c5b48a4080f301e4638407d83ca192415e807c83cb366c6af8da71b5207f415b812503c924b649689930c9239ec0c18c7a932739a40c18c70925b05ac0b68c9b0c9232b2495c185030e31d2477d2bb108519867cb866091ab29e40a58ae6914718641264877a85a1cfa3cec6190f37087412547998bba24aa396cb3916b1079e0f38c3b167224b2367c8a32326092a0f2c3030f321e6c394872d0d9e45c43ce82d5226a079443b8d9a8f3b333404c8c4a896f17ac2ee80e101b212da330cf55072e282225bcc1714110d3e1a784b7031a2c8a25bcd03031633b2128cced1a760b5469640c99a5e39a40cb8e1a812b0164528404d917e23bc29b88d4802f013432280c9012a005c9a385491eda01c200bc251012a457432284b70ad622f447e8b4306c60d84832801684a30944064809522ba191425b804d0db609dc93980a3004202147ad85490aca4cd45a185ff0e020dc411b823d180e4cf49098b2084a303ac04ac0c9094614d402686450a0a141c1b18f5b0a921594241809504a222f49738131123a0d8400bd0cb002d09463ce8276812b191424183630d461b6c0db90c101be0364069898f17ae19fc14a8095117a24741b08017928e24a449c80171295025632284831eb60d8c128835d06c2025421886611326051c63d81831af9264e52e89cf1466005c53246618682296452f8a2f002e2732218ce2d1a86065c73d4095886219240a380951ae6060c73442519eb60d8c1ae89b30da217f44ca8991130e25c431083db0682198410b8faf17b10326064804d0de61b6c8ae825124fe400c07585e30bd64cf40c485b484a3032402686f30b6a013437980c901d6072c8ae86450db6264c0518221010a15ac31f85d900e1032602686f30c8a14142838363144e03242b2927f2006120c45e83f30fd6247405c8a4f0b020d3c1288e2d031639ea064c1cb15462ab41b0891d219603242c04aad809a4b9a551c37514ef072c1b081b722260384069891d14e219247478e3b032e354a538cd331c42065c7374a278a0e14140268a2703121e763ce92e6944f141c02686f3144e49fc527c1b70bc617dc1ba80d90499289e02681cb036e0dd407080d9133330543248c2c92af4ce4324805192ae01424c9cbef17da3b1a4b5cb77075d24c606d8068839721b40e5404d86da01320d9c06100ba1422026c35703660134588915d0c8a12dc2a4856501d625ac5a190650bfd06ce1b681b292370d84865491990da0b8248bc9311db506ce0d98645009a183c03844b787a6108c2844439922e309448d89190872247a0d9c04d0c8a45744c981b324fe03ac1f980a3096e16d602c8960836701348ae870101d60d8c1b0835d21960d4c322899301861b6c0d98999096d06ce0e585b503652666051824524b1019e24780669263192475a488f911e2d9c0c6818b19d11e7606d920f00d117fe05589310bfe1e74592495792ae30446c945b58b6a19246188eda93270f4c246498f8c8a15ec2bc8b0892d7492409b83d724d1255e4b58050926319240554915976222f2440cde3164e37723bac18d03161dd4498479d831a062c3248cec8bff19241a740ab93322d1c05581971a1516d6710933f1cdd12de99c8649183d0e660e58581123903b609180ed0a9e29c4751903c86f31604062818502f605bc636434f9c0234540cb8e5083cf30ec2388957144e079a120d1f3049506b6247834e809b141435186db06a60d8c1ab835d06d60db41b0836f219601349a3854906f206b40e581b3131e16042268e3a836724542ff85b4835b14142a483790186119c48e81cb0b0211548b98241170a06cc84581c522860e643248daf096e39bc0d68ca087333afc75a81ff15590de6322886d1762014458d82e197fe0b82028ce8f1ba6058c76d404d86c2432c351836b06de0db4380835d06ae0d8c1a985050db619142b5848309262ddc93c8881117a013440588d301720e6425785350a360142026c04d17062c1c5f08bb9173a1e7460040518d72191433d88d30b5a08bc856805115463d542df8b39014607cc52085b5018a2d6c1bc8b2707723bb22dac90d1226248c05a890e8733048c28284a71f32450c1cc9253149e234c2d685b50ea2028c4c980bb16c62474062927716dd2206440912901722604469880a9103124c3228483110229dc257851b183e091411985f916cb481c5b24a7798762ddc09185070a0a1ae42538f9922860e6492985ad0b6a264c00e80bb12ae25ac6188c2892d705ec0b48d7c92af) (q (ReplayFast.packedGroup 6 0x5a45d444f399863a540b28ee28943464c0f882a1058d11ae79c8482887331540bf8dce85c30b84404843918da06146b7443982e605bc6234437886e2f9c6c9443797be05dc0bd8cbc879f336c61f816b1a090e660b7892a838307045c0818f032637ba0e0ce551c0a0664771404d81ae420200ec3d7239616ea00ac31706fd002e48d8015213a007402681c10016108420e864507ae40bc11b858c871f0d8c91442bd87ae3d920e0c1c1002a417c2f585dd003a013400580db226e08ec37881e7839e1522026c1c1001601341e98645002a3d3c8e7404d802a417c026933b079e17ac84e800b0c8a3f8c817404d802a417c2ee86ef0bd63d3c00e91290016036c1c781e7226e160429785070a0a013449841e79e9e2e4c1b8836d046e0af4167897a8017070400a8f4f003a1a8c82f85e70db619141cc80fb0016128c88c87470cfd03ee20b8482801700547a7801d22520e3c2ff839920be17ac84e83b50946141c28284a70a663d6c2a4891d07ea17fc396803f0d721b2c0918995001603ec43280a1119a01dc0f9820d00ae079c324846b1cd6161459a4399802a417c2f58f4f003a44a41c7864506ba10dc1cc83d322b110de040815b0942055a1ccc5ff0e810e3e953801c86f329e419e8a1a8383191400a909d22c5007600a909d003a19148b1406382ee018a065c1c1166502f606580bc858b0b149a99360858b0b140be8179163a30d2162d30526aa22d2005cecd086e192400541c1967a4d24711411991ba04649ac819317d5046608c8195032605ec6624119a69e06149a8400b9d6e3ac46858d89001637da07ecbfb02ca058c627407b983e192403c401d802a417c84e8f4f076a1a8c36d86450a0e03f482d8399003a0a7c0ad81190cfa17ac2f685dd0382129c213838b1602004403d41c18bd617b42ee842b0e7e1c7c1c8807b80b60fa4421401d802a141c07e86db0d46417c1cc867d00f60d743228f4f023214142f585ed0bba42740e08361094e00748e2824c823301b408c41c18bd6177421587310e7d01ee36d86a3002a417c07e83990a0a3d3c84e864500f60b147a285bf1eaa04668a5887680f70054351905f01fa1b6c1cc905b0bce01ec19786db06c223aa03dc0150db61a8c82f80fd07320cbc819905b07ea141c2f385eb0bda177484e8f4f076a1904322836106de0db41b581e502324144091824b160207042c580bb00f60e3c1bc88e30156223c7158b1318550e3e5fa854f071e2fec0ff817717ed0e662f391430e7903f62828015213a191407e84390732129c1a99419215e16fa21cc01501fa1a8c82f85e70db644641cc84a30cfe0cd40ab836111a50e6682f85eb1ebe413207ec01520be03f425185eb0a6609e21b3cb571c0503f6283801501fa12bc24b811720be177437788731e9e42742798367087206241cc813125cd10e600a905f0bba1bbc43981cb1e9e19142418507036e037c4cc8a7681fb005482f85dd0dde21cc28285070bce3d3c351909d0db613cc32284a501fa466408c831706ce0b3ca0c90ec86cf072c322848306de0db448c8917122a302421c40fd802a417c2f387eb0d461b6c8a185dd0dde21cc7a78645090619040e5835d01fa0d9c0c488bd11c63a3a1b3c01520be177428385ed036e037c12640fd86ba1914241836f06c203f41cc88d3017100561b3801506ba191437f870106c60d840ad93670a4e159493c8c2122c51cc61cb8f5486cf00541b386a30c8a1cc239ec67f09461e62398c70106ba056c82085270aca030c257848308222f322c4c51d21690ea610b8a8486cf00542c486a30db61cc439e80810d461b6c28e861709460ea4820856b223202841b380b117c91cf635180150db6030c88c85890e7a202c3a3c33511051cf635180150db6030c88c91090b111cc63f4833122324104061472986920d4c83745898b1203b40f2458986ba3d6c38083d70d460054547815b26ce030c2938bcd0b1212ba23ac2ab005910661dc8e348667020419981568753056c2a4833520d909e67ad8548845728ec05389c883f3061c43d816f1c95044e4be870b12fd03f613b805106da2ec2076c3e72189026e30c82330bf101e62a78d86802f041c8444015802a06cc00b8f390ad60f8c31f86db0c8a026c1e98bab0a1204dc076841723ca1064061838300f2125c07c40ed8db61bfc00a81b3002e3ce42b5809b089a0f4c284813701da19ec33c87f281db005404d80171e7215ac1f1863f0db603b4115873c81db005404d83d30a1204f400b8f390ad6191407583e30c7e1b6c1bf822f1e8a01c204dc0151622026c07686db131e45ca076c09b002a03ac00b8f390ad60f8c31f86db17ca117c5bf813d06c60ea41bf822d25b5026e00a80171e7215ac1f1864500e20e5c9c54079a2ae496410e888c8077044c51040158a0e005c79c856b07c618fc36d807908f206dc00a8353062e1ca200ac507002e3ce42b5807908f206dc22684450a0a1bfc1f1863f085e40cc36d836306ba0d848658015007609dc20b8419018617e411692e680770d8c365837f119a00ec2d088a5108a210442a885308ea211a00ac507036e141435c90330c8a0dac1b68619257623342d0809b0bf208cc44080ed002a0de204dd1e10f49005628381b7018a1414466861902461ae479c83f50c8a08bc2fc879d04f20abc07380fd0e8e) (ReplayFast.packedGroup 6 0x39c4651816b1b612c9e2f485f308c12c962a1940e9453150c5144b23994a36cc0b58e72964314f454d4389a87e287c1c44aed8dba178c2f583e72679269e72581991bf52616687819b1c9525e64d38985067e25e2114c22901212b5675f8d9705763a7a519c031005e31424d4c07300d6122a499c001071a306248cc1ff1ffd0fae56a863508c2169c1f541a38b5e068a3b1c6a9232d161e7828d4904ae3be2287c5fd126513ce363867e85df03c4177811c856706340c58ce684332c7466e4181a33a1bcc0c088c1160206048c28abc8303086458082b30f8a060457689630302252c4b087c5129e0d6c494862d06b224e434c87f710623f242878945091e20848a89091215625643b1892e8567086458082b30b0e0a7c7938f5109e624622c3cf2706b23764279892f12720ae478d894b135246f448e42b384322c0459082b320b64c342c34825936614ec4d04587896242dc2558395062a20943da87ef0102228a159cb2104322c045918aed14662c942588189071a0e5c1ad89611296253c494892f12b21a64247862d0d1218043fb8575106a20cc3f8880f0566161a592c08104322c8c98687b509552c8e5908b0120b52c8655181ca963f087ca1b49fd992e27f4620421996022c7c10c88c1271a2af210ccb1f16020864740887311c5086658f8b0106f2060448e82191d2a070446d904510af215c1644b1f9546056a58dc0810ca12b561e5845c957b476456a89b50ab62af21bccbe906f22fa41a0834314092c4e4fb870513e928ce5198b0a82bb2954550815d146d10462089438923324640494b0792c24af44b14b01954615b2556c4bb15412a9e50d8a1d0e0e285a552cd251c1e064475041a3851a1834401824d041e068a514d40d24fd13ce27981791bb1185630a939694170f9c1f6848292df25bc505834114512a8e24984aa953f037489b442d80de50820e3c1c708592a1686c86711ea129de7aa889694cb1c14049431986360c6223fc48108fe01da527c0732825153e10e802c8a5b153c2964a418dba3f9a519cae90a76258a486c90d14f1289e3068fd488af115c5114a218a92129c9d249999b6205dc651499397d63812203c23323ba101c2fc498f813e288a4bfcbc51a3125f68a38652925b4f4c382890d921a2c2a495c0a10902205248fc91f1b32325c0b58e56924732fc6ea816b1d21247e48f8d8302ca317248fc17702c6320248dc631122d24660e68962922f0f5c2e040b381ae02ca48ac633265523ae72093851d2907560ea85a31f411e6e15788eb0f351d463a8824b04422232489cde319f606447244911911e2fe402b8d13032e37fa487c63508c924360ae8a50902b182c40a49039ab2063474a48f9828e258245ec5e30bd6194a423c4050ca52056875865286330c6403b47f3814e2052377cf43220d151e14c8697220e3d0c5ec41af804606ba00ec36d0039114e55e8707157501c69ac87f31c8206446ac401d8c8a01c422984a70bbe15ec27e801c88a70dbc038845307ae13f432284a7216a150c2a38bf10b75151e03884530a3a13f484e8adc88a719141eb80710a8e456c27e835716862b7436d845322e617fa2a3c4fd0a8e01ec45e454789fa01c42a386450906114447c45478c8a211c25385470a8218447a2840515ba007422886ef213923e61ab8adc91d74ec493348dd9692318a42ec3f310b911661ce8d131bfe065c727439d873a34040c88de8873b06340c58cea85ff0e7417f845903262d82031c16300c5233644f8bc3171e066c59f489f90f62ea40ca8b3a90f706340c78b4e8ddf15bc38086db045d01c632280710af615e427e85ba80e30dbc27e8645113e1bbc56e86ad10f616ec038909c90f712443078add0e824b140ad46ef89220f5c322860f20661bbc2e285bb0bba081c358887b0b41227e27e889f12ae22f61ab85b4913f124432288470c1e2b74228909109052206422891c90f70754257487781de442242ac4991ea5211e2dd90f12296081c7e744538d5a1b6c09b8452908b258c2ab894e88a745d4229811489434d5c9b04235a1861282093c12704690e760a0839c908304a45524673913e3d220fec1fd0ce506ae0fb81aa8eab04848b8433381ea0cca3a3cbe50e8d03a609080e88cbf125432f474d8e9a1d52313c21b11f115a6313856890132af42348aa08b1b2dac2c68bbe81ff03fc52947f38326065467847eb831e065468247e9a34a50a23cec9f50e0e27da0e3c20d038d1e666e78e8b02d632e23c1c0e109151dd654f870715411c7e7ad871e8e8f17bc2f3846087930f241d847418dbe40e239fcb511ab91cf661c818519911bee37d88f28e631c1c4da471f92c61c1c4b0454f8ada15c41f6927e8a5f012c01687b5070e12ba279cec91dc6061c6cc43f987f23ccc66183fb1e5d07ee0fd8e9703fa3ab221ccbdd08710ffe2be857b0bde179ca2043fd8a9e13cc297917287f30ff465b83f9197d0ff61fe83ff1e5916360bd8163174913ce279858d02d205fc640458d9cae05cc64b41818b1a1c7c72b81811d291c7e0b381751dc516367648e8102d23c9a0fcc58d03f21c7c6cb81671b011c7e43d81751add07e62c681f902f2304a2c6c58d1b1a21ec6e0458d83f23b1c0b18e7e8b0b16142c68e5702de36622c6c90302f6360a2c2ce951bb2058c771454fa4022f02297cbc31866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e26d8538800f124425980bd01fa01e40ff89810c320fd40918539099a2cd43cd80e7000e03140318910800f07fc08580070d9e015c6b2817718cd14e629f83c483d718641bf824d21824b940db8221043a07ac02e814b8f6a41a2029c05103c6056c2b7856d085e12cc0a5854910da0b840b7934515ca2b740ff860d0c6a4cac2268445090e1e6413d87850f66014c43a842186de102e12393e70499052e028814b03c70d5c95a8c408297311c2b7408582962692028cf5b010a0dac042836f010a091429c86db02b60d84380836303c6152499c8b8301864cf406e91ef00a1078e119824502b6078c99c8b830186451c4be805180a2192415bc99f142d078e914815b082e45bc3298175828a136c01d858c810b021400680850a72056c0fc83610e02152411c809f02ea17c48eb882282eb07e421084170ca6103436d8bb71e8a30fa042c5390db6056c1bf90c11fba03641b0870106c6259c914840b0a9221b405181750046021404181e90bb2076489282b70b2e078a205c37f0a721c0420541e382b629c42e1858f0f4a25b44cf81e2856f056c0ba82b717291e96512864928a63a3c0a48147140629b215bc15b102e25e40b6814b1b420adc4bb440b81b206dc02e815b12ce027c3d292e50db6102a2c6cb43135d14e67ad853906de15bc0ad8ae5109218d430686530a9221b489291f316d608c229ccc490ade056c1ab824504662b944248b5117e2152443680230042163429c886098970d5c5724c499eb615bc0ad81f90a9221245724c47a79a2b92613d14920d216ea5f8c3111092028a0dfc5490c3207ac1cb8bf1133a06fa2a9c1f9028a154a605cb9b179e117a591cc2716452dae5b58ba502da302a2a9c22d0a9113ae35384e909d6012c9d5855280731f842cf83cb00711ec6248924d0f6213aa596d241165a167a622c36b03112f9e7ad8be72481310e1b5827696272c4c0494c419eda0e6a61fc2130b8a01cc1904c19a36615225fcccab1cee05ac6dd4bdf9eda16ea5e2cbf917bd239e32983cb0c620ec20bacc19178a05d40c38d748df71bec4734c3b86da09da61ccb030a762b8a609cc791af605dc72743c598260f1261ac6a71eae13b2618c4ff09d5137e3188b7509bd30b60358b3c96eb17945ba4c2b8c6a2ae43294c29a7d6024a5bdd3d91179070e30681c28d9f359c0b18de889bf183440a929b0495070e0e186cf0b5207c2003d03d000e224a26cc4df09b22dea612c0db1849309e6138171030635d2613cc4f02da31ca612c22d2679070e0e19398982f37640c18cc296e705fc0bd8c348e77037439d4817982e39d22cacb7324761652358c49909d213ac358881697f32fe40bc934c8b2b165475c40cf8182033c6a14c238252308a402d1f3176d07de091880503fe07da402c27b1ffe1e141dd83bf17461d3c4028dc4984704946b14c119822309a610c233048a17e25deccb1177a39fa60ccf111b7205b473a4c179bde341473780071cc505be99b8c1702e605bc6274c1798e606146ba4c158186131a269c17b02fe310a264c4d3099100ce01880331b09122e06b848a9827304c62c81651afd304e0bb816318f930466088c4b02ca35c2608c17702c631ba0fbc1f718452fd65fa8e4697a32fa45e8412b9d12058c6e64127824e04ac6084c078786301a245c4490915304675e8129025a3652604d1771a3d00d601880351b95301e1e08f1c97db2fb476245038a06140403b4c039cfa32bc0b58dbe8083010401e8d2897a32f447614c019ac637940b58c6497d73c3c7168f0117d6350a2cac5951b152ffe1c2817902fa313c15b8c4897f7017c02e832097f335d40b38d8a97ef39ec6de816b19592fd60b68d8897df497419c4bed9b7e05dc6574beb800e3bd25f4cbe902ce05e46be4be99ca205b46c94b959a8e2e547174be7883a15225f2c491280e4e7a5f0c043007a34e25efce731b66058c75c4bdd99a6058c67e4b7b87962dea245c3c709152f5e9208fa10b3d2f167888e7302de36ca5dfce811b8605ac659422d845a45ba205c40b0842107c2584bbd82d63702204c4ab081212b25dcc40f0959102e8d9925908152ec66d48c9b02d639a20f5c61903d5102e3da821d081617e20dfc24d048e06fc3da858b0959102e0a2840d081612c25d6d2590ca12eae64981851b292e766eb8edf02ee33025cacf03000e3bda487c0450096243a5c1cb83172a05ec0b48d74972b4dbc6dc4b839c923afc0b78d8a97032e046dc8ebf02ee32a25c0d42502f605fc6274b73994a4c0c75c4b6f8a7a1db20f1ce2f1e223bdc0f18eea96d319bc256431986321b325b3c29b219e40b416d4b63867a1bba143c619050d280e1a1834114052d3e02c8a748fcb437c02c47198c322edc2134569873e15a22ebc6d70bad12a634387e50e32160c25486ec81fb03f45a744078f7e183411d809b080e22f25b0c4391da92d6e188860d16a2460229cc53917792d669098bb2900f18dc140932a8ddf1bbc4034b578e0e29d213ac1ff04e915362a68ab6965f2f045b68177165d2d464f9920e969f362c644816b1c912d265dd8649086d231665f8dd502ee3b7245ac8c5116907160e2908a918b231464b817918b92d1e28780b4967f23f45724b3da0b644dc0518085039d01f68e1860b00f92ce614d8668966b19fc8a184a30855001e06080069667) (ReplayFast.packedGroup 6 0x147429480030dba0154380808280ab001c29481270a3a2f2402a80030aca0d845dd8b81086e19244cf93b4824f01540d780070a3a14a400185650ac6452c24183630c3210ac1e6909506c24c1c2e14055800e147429480030dba18cc48a80550107030c61040558006001c37f85630aca183431985270a3a01544998bcc80ab293c94984aa8007015400388fd00062b9202ac0070a3a000c028d1e715c9000e003805500a2000c06c81b700ba049c28c836f01064b9499592e30c62059e94d84ac824f1b748018aed259618d43df860b0f91020e06c81b700ba3f7486086dd24c2049c0b39217082e183401180210106477443082490af207620b3c6dd20064b2c31a84770f7d049e06c81b700ba4b947ee86dd0c1a08cc0939217082e008c01091dd028a2182093d00314824b2a087c39918a205cc6bb410d980614fc59140e59e72293a028c05117364cac0018051173618345e78055000e45ec02e813b0f921464306840b09590156003800300aa0364972928d1fba43048498b1b01ca4caa084c5270a3a12aa073c65301cb18c42e040558006001c29486dd2182149c28e8051048e18343b8802703b200843fc93090b460da494d837d0e4101461b78003800e01442b080e526ce1474293810f00062b9402a861515ca183c9b88655252612b202ac00701ca14740018ae50c1e10b481988968007043c00380e50a3a01449b2863503122eec1f686dd0c1a0d5c0869061088a02f40938645170207fc13d87850e9e3fc430681890a961d0c984822f0006039c077836900aa0b4418082fd0d7604249e98aad0e0a2d8c4fa410992fe264c56a81910211000e9e5822f01de2e14091800282572d8421c8d91030a323a093c5f10481043e003805101ca04ac093863507da1b743068c21021d049e28e8001071a2b6489b8a9f24e601bc88a89ba821f18d444180f50036020428e83ed0ac21b740c0915d018644dc41788f508ee3fe41b492bf0d66450a072c007024e0b84072854315c90396093800700a218d4322807901fa07fc1708519130209dc1f685610dba1834117930914820874072847b089a111405e827b0f0a3fc41b482d1021e142425381b3026e04043a841278256001c02885610dba18d4086847708fa1efc33c9003226612b45888af2821b0144072c63526550146093805103c62b92028c00700a214740938bbb06fe15c425980e520c202f4322851d170207fc29486dd01864c24306836904f60b443c28ff10e9e059c09182fd0c961d0c11780e7021a264c269873e82cf03bc325874281cb001c02881270a3a14a42b884990dba030c984906b01c9049e0038051024e0dfa095cc4b06fd049e199851d0ae21b740b3405180a22cfc00340e989be4cb2028c645000e15c424c86dd1e720144170898100f203f428d930903fe0da416880e920a202f495c827b0f0a3fc408784cd26d6129c1c5805b10c5043e07e8127078a1b0418040e985a201e407e81ff0c1a19142598b75017e307c996824b04f618c494d8785170e1d3c562810f09a2133409181f526622d4c0fb824d0e462e8c1df818b01d235e2087c0fd024e0f141e184f680a3001c028900324fe22f406e8aec80a3001c79c857100a226c421f91dc80a3001c1bf860d047e3ce4119805106d215c424c86dd265a179c93d837f000e23f499691290e5a183411f8f39046601441b482d10c8a15c424c84b30dba048c0ea83d7099a129c01f81f5215a11c42cc891b03e609f4126827b1ffe1e143a782a7024609340fb810f083204aa0eac3690d6a126427681d50959059e60a90bc81cb4d9c5e4801f01ca495c25540e581ca10dc5dd8b8103fe191405e8123056e42f426684fb00ee08345c280030b620efc1dd865508723b2a021c39d17ea059c0bc8d72800709ec7ff87850ed2010c01e800317c2302466b439d9d5e36a40b18e68856f13fc09f42a7911e0ee41ce427d81564a12126cb791d9a3ffa0f5c57b0dba0fb488541c3972626ba028c6dd06be18dc7f582a7126a496456b8a4123b9001e003837100a106ae4c78548810b02144c54113803a002a028c15b000e0db41ba81f902ee014413e8237047a48a40d581bf0db60d8438084db1eb630945ac8bc70076044c4b641bf9eb62b920d5c15b02ee0db41ba81ab0db61c047ad85528357056c0bb823d06da467a0bbc375187501461468007800e0dac028416fa29626a4190410b962229f2028c00700a2056c1b98276813318cc31a856e80a714e407e400780a2056c0f18053000e1524436809905c24d1407089150215026602881e3000e21b42a4805302b60b849a28fdd01321234085cc370c9225b41b78bbc81330b840db811f02de4d140ff8fdd0c8a245430692d7090a0f3c2438445007a1e642108b87115621d2003c05300a2078c003809906de014c003810b00a2078c04c806d0ff21b6c0ad80fd05c201e41b08701056e192460f8405085a08bc7a2410b8902245204cc06d00de18641bf8b9b179e09340708a0923de088421484a7037d001e02881eb06de01440f5861907ea014c36d81e302b603f403c898106c21c041b186ff11ea001c2c6810b018a018c81e8893032e31b404c872f0e661d143bb875503560aec60891931c85001e05e815b01fa01e40ff82e10db6191448a8849038609ec202840f0ad630443c2874f000e)) (q (ReplayFast.packedGroup 6 0x7cc59784fd07fe47620f9c1450bce00ec82f800f09fa15ec2be943f07fe44a48ec8b4d17822db42868163174e265417381f2807700ec07691df048316244c0403b828a1b2c72e81450186141c01d85410ad615b41c78746807705141eb85e70bbe483c93989310e8e194c7c4913701462d9401081c3249200ea0fbc291039107ce0c88b88824f2d649098b8d02da2d5204cc0ef110500261468099122a002204cc0090db618cc0fb80a901320c140fc4099800202a43198099024e505a04cc0810c661b6c0ad81570a520a8c5db82cc80130264000934b051a0b7400486d9048100260008009074202a47f482dd06d24c2410d851b03e50c1606e84170f7d0026054800103ee0b742b685710a3618d4a048bb700110b7605481f901330c140fb80a900023d6485b86df053e02047bf82dd0a3a15b404c859125350c160fb80810152000480e904102b6055c9b3852700360a8c60682dd89561a0c09e82dc80130c1400441f7815209dc0c481f720810bf6030805f0c450bce8c98c0503d10b961f38b7a85bb131c28442b795560ada153c6db0c660a9a0f9c1f30a91090636e8240854f182c42385f8845b025452640bf89a20a9a054c353000102662638d1080071b747c640018002000c172835d1eb62b948f98afa8087192402140019eb6000c1ae8ae50152000405f80030dbe0b74116854101310b7605480bf0a82090205fcae505ca02fc001821f067202a42a4851900020d648b6874b051a49541bf90c101b24b948c6913c8153000c1ae80a905ca02fc00182dd043e1b5457240a980060d7400080bf05ca000c90787c50dbe15bc572821f0c1a02a2172c34900050b762b788550ae10876319897c824f1b7c54f821f228d02fe0008081000602fc86080d9251a087c30c8349024e41541a8851d212e0872093c001017e4a9409d928d024e185c07b91b2843b07641ba8822824f000c1ae8ae50006000405f821f251a1b7c3a5835d25aa15bc2948f870c624a34093929b2591049e952813b163502fe001821d00060d74001835903ee000c198800101021d2c1468bf10c1a0dfc2b7821304722fec53e85290ffe18c4328929b17a5000605f867b0002000c2f8833906de260205fc00306ba049c05f90c100063f7457290550b89078e5cd8247179e1e040ec4127817e000400182770696049a05fc0bf06ba000a05fc0bf03c50ade2b68fe50ae10a9e1eb8abe821718d42fc84410ca502fe001834b06b20d6c197836b06de0db408580bf048109f603983b0849b244c1268d0d032e37e2126c18d03163392120c77f0add02fe00080fd1626000c36f85190cfe14e400080fd00f207fc942864509b6133c091857122ba10bc2538241089a115405f82f316a6307c5c38cb511a2304c5d1818b1d99090603c80c500c640f4449819704ae0bcc722410b80020b82076d20d162e2ecc0c18b548003000c12083310bbe1bc4001824100020e34076835d0a3a15bc57293a50215092686086228483000c07681f7043b0d740df41f78a3a042c36f835d066e07ce96a856e82173edc54740ed8006042c07681f283eb03847c141f386ea0d7419b8f5d15c903b607681e3963e000a093c35d15c9042e0c480ed8662000a02ac97f16e61cf2028c023003200841108860800f1f6475c400380060dd40288055000e28a4001800700aa039411e8051051a03b42b286dd0b1a3ce40fc80fb17a222cc9da8147067a2e5c3808c2481db001c001805500a20a3407640518006001c02a80e5051a147429486dd00a2030c3808bda81cb09dc28e818880ab0db4001c00300aa0034001810b000e07cc02a856506c6078c072812703f2010c0ea89151eb62f440fc85350c922c0c50b8a7513e23ce45a341f38006042c07280070dba049c0fc83690a3643ec572821b0c1a2c3498441e380e601d419041b397ba343a0bac1471c9605be6f2819119f9042e00380e500060dac0fc851900aa0b7417283610dba03b408592e323ae19fa085c30b01ba485c00c871281cb015404081af000e149c28e8529000603942b1856502160d8411c816f226e2f4c1b19095260e309a085c6dd06c218cc11c810b226e182c48a8b9117590396003851d00a20154441801b000e149c294936700061b7409380e504720da489b86370436182c402824881cb0204184830b02ea4b8c5f891d701c905d623f8a9e824f0dac00140ed94522b9202ac00306e60152072c8630ae1015602a8c430005015600180070a3a0dcc622400380061c040768007024e03647ee80e52182015436e86230b8a184c79c933c824f001c0938519000615940768fdd01ca158c86086dd06de0d8438083630dfe091c8c985c312d61682093c0070006158c0768fdd229a2a8a072c007000601540768565122a03948bd40ed80060dfc3808361000e159409380ed036644a428d80550dba0d5c0ba8c208367001c0938055000615941b0846b183e01e407e8649133e3ce49da40ed80aa001c8018127000615942b1837f06c21c041709129036649fc0768aed00d60d5c08d81e30bfe16320f1c9af15362c0c29e858083671b745058c20824f000c1bf89150c66015400385650ac60f540d9812703ab105c8ee41b387aa1b7480182e101ba101a093c05322ba3ce49b54055800e000c02a8fdd0ac64534084408388c6194a02ac37f000e) (ReplayFast.packedGroup 6 0xd8c1b68371068a29cc1b080b114f2261c7b68639213a008c22893a701aa50ac1d188b309060b7a1d1d195000224f206ad307074a4bea011d09d004615149d488b309060b7c28e86f28047427431c80230ad611541d191cd277250ac06a44559eda4bea06ac24d05f62812058c37506ba0d14539909d001224f2011cf3501aa02c422a802323990d161b1835d139a0db41ae834515063db4146858f0b750d161ae8345131a4ee44bb82fb052e40321a2c3610b1e3dd41b8836d06ea1be413982db85b6029412e42db83be163c13982db05f61b0412e83451d520a3415e43458322384c70b8345057a1ebc32289c285b73a9469381911c2109661ae88a506e20db41b1836106ea096444c829b133a01240228f5b0b2623fc43788850d3e077c31482170eba1dec3bc87911e820b6c7bc9415032e34222c9c34112520d0410b87690d3e077c314875d0ef63ecc2c94769933a214a12cc99d06c609cc3b4887f04b2237a3b4c36111311d8e406907f05211d7e5ea860e8ebb306c1bf47558922179a3a8c4650ede116a3a7c7b70ba2207a3a3c4770eba13e236cc00b21bd182631b86dd0c1a201c286855307da0d7c9ef457f8d4e15fa045d0a9011602e21abc6a709990c1631883571eda0c122d4d383129d12d61b0893887370d8c4944293a01620643fe87970fea1a1417d8739096a0a4a182c6090db20d5c8f3828d265616a4182839a8d3b085c34e81df0ff51c8618b87208e8b19d4255454f8442153a3a1c19513091d063a08d991992066c6b747418e8233740c68d828e8306540c78cc6861324944a1830914dd1cfe31a84608e7b139422e863b287d092e132837e8403080417b409d90be44f404e824a885b1834216473b8c0a180454847398d2a43fa399c1e10d99022e04584288e5f052449343b3a68e114484e836306ba420439183b306591ca628683688ad31a742b44723a6ce0ee2390c28d22450c060ff8adf06010b9e17386c11c550ffe1ff887b178509be828826f04d51c6607790111f6a418a37fc33106fd00e672e821300711b560a88f72801f3a4c3608e768007003c0014051801e0142182c00f06091936007864c8d9f003c39d42a7801e0a9a10ec00f04390ade00782b68d67003c9ce4009801e0022085c00f0215132600784c88d07003c612467f801e308233dc00f0e3113ce00784f28cf3003c93d4673801e1d8a208c00f082119b60078bda8ca3003c5134627801e465a311c00f2795185e007897c8137003c04d4615801e1d02307c00f24f917e6007933c8be3003c5db422f801e08ba135c00f04d517be00789a28463003c11843a1801e0e82111c00f044502ce00780b28bcf003c3b54203801e080a2efc00f0f7d16c60078f628b13003c431457f801e4de22bec00f2851058600781608af7003c7694579801e3f322a9c00f2055150e007919a8a73003c82c4531801e4dca28cc00f1f0d143600793088a03003c7ed44fb801e4c5227cc00f25a913de00790aa8887003c22144df801e498a26ec00f223109a6007826889a7003c93744cf801e1372266c00f235d131e0079174897f003c8b94487801e4662238c00f22f911b6007918288d7003c8bc4463801e451a22bc00f11e910fe007880a8873003c263442d801e3e4a215c00f105d10a600785f88843003c33f4419a16a22d2205c6a70631101e00784910dbe39743f081350fd10ffe44f8b8e87c3029c10b86f4879f187c4cb43b9804a00ac1f887a2849309243ca439d86a62a121ccc347216d03b633380ec871f09dc93981b286ef0cc46a44351878a1b0407e434f853a0bda1a5c147029229aa197c8f70d2218b44b943218e960a341a4821f17de0dfa185c70b12a50c260a4890885fb051c804421984324d42177c3710bfd0b9e1738d17032a064c67742e79c7e3b8216fc131069d0b764d3818f03263792147c347002907ce93981f305fd092642e85328483003c290874083ef0f2c7fe41f3823647fc08e41e1801e0b7a01cc0391cb9075607a872883930bbc99241ab851e24aa0afc501275505161a48b1e828723bc16441278d4212fa076c69d0fa1030e34c875e812f03d40af400f8186003c17e8096817f095c58940979e623d6c007809715e608340368377017e105c59e8548817f3cc47ad8145017e0f5c0078248817f02fc0a2800f0af215ec1eb925b06fd02fe007814507ae188c106867b162202fc8f5867908da162407c85e70be2177c2bf824b0356115c33981d4812f003c2f385790bbe15ec1f0400f801e025c02e805b036d025e04b800f25d245a400781390f26025e076800f0e7203b42f385df012d03b63368ffb0d99025e3298f8909f2003e04b80ed024e19ec00782c7046e17c4a1b81c8801f03b490f81270286025c00785308287051428380ed024e05141eb81f6824f0dc4076c09725ce051204bc0c3024e025c0a18f5b028a049c07683d30be2177c283824b16b60752093c36d0bce177c32980ed828a003c4ae81130e3d00ee030805b0909003e0a2800f027645ec0a2800f02763dec2f385df0ca6003c0a285790af64304584400f8076003c07681e1024d003e06181f304822cbc4c0803b0bce417c007857b0afa051427e943f0bde4764232804d06a6177c8f98626848309040f9c14500760f4c8ad81d51eb6141c5ad403b828a179c01d905f001e))) (q (q (ReplayFast.packedGroup 6 0xec00f432f810e12820c5ce3103163b22182ce571d0205e46c140d59c96035474042bda162444c35684c6845b08b426b90ca81ab06541c74037806e03541b08058824f13f40054059806e016406ac9b50e0e035202cc05901ab3d6c4d94059923a0d744c38341006e01641b189710d461b6c4c180d50a962474191829b282219a43d489a12016158c2b283f7001626b486f86390b56124c21f8b77075e16b206ac037123a3d6c4d98127130e0d0415e8971060a260ca0887a920161c1c4da83f701a90c167ad89b3006e1c1c1b089b4857b3d6c4d9803706c61cc2093c12706ba26d2093cf5b13661c1c01b40d5a13a26b201bc9af00a226d4319891d0c1a0a341b0865313060d744c3803705361bdc1b1897101aa049c3d48bd906820cf44d993b912f5049e48e87f120160fdc4d685a70b460c140008009135626cc8bd813927364c7206ac91d067602a4a0885a70f524fe44d6403780a226d44d78f5b13661aac4d68361130624744c3834101aa182401b897081ab01444da89870d5626b41b0898306c6238c06a4051935e100c09386f90b4e014415e856f17ad0af643283110b6e21f2028c60d051a169c4d68255024e268448e8f5b104a26cc4cd82bd132a4f3402885af13222fc44d581450d0e261c1a084f4857b123c34b8488824f0d0c4cd81270a0226541ac85a7130626b4304876712e1049e4c3891d1eb626cc1a083431336169c4d68609024e0af44ca93fd073e417215ec86506220af2093c971042e26b4312899b130650440ef87a9201e402c41c8127065d0d0e36e86f910ca1a9c24c8343040613dc3ed8728868725ec1a186dd0e960d5c2d7925d1cb90d0e7ad89b3123a0d0c4c385a7135a182434b897114c61bbc807854b10560e9c82d8990880726bca179282876717548df43a581de42c21a2c133067f4a7c08a430fa3ca18d48ee40b3889a02ca185c02b0b150b6630680508223044435a8c30857b1aa42db830e84fb1cac67942738b020cc49a0425b87c618d4336884884b3106448f423d8c8618f47d041039c7a3c6416a8efc81c704543d8406989fe2f92011c28d004609641b8836d051643ec2c686a3101a41fc03440d5a7b625c2011c25906e2008c351880d20fe1fba058c5eb0a36417a011cf5b01aa0d8c01180b101c608f44fa827308a2040c10b829b21ea1ea43be825b1575040e14d89eb1562085c12d81030ef108f607180d51eb608f4573424b8d56168211ecf5b01aa008c058836315a6054414d86a1020e1544247893f0f1e1f3416c87530126123c2a886bf26da27d2081cf4112aa3de2071c36306da008c05880d501c6152c2b18565020506c608387388207420c4fa8abb15a6085c05388f90de9038e08180d50162008c12c837106da0d8c1b0835d06ea427414680e30126092c592827d15fa27d458183790c39038e31f80e282070d8c13293471e69035602c80d506c208f408192c50ec2432c2554103836208f41ae82bd02060a3450b41038a6a040c01180b105361a24866878f0e72024a15ec6e1051a421a11ec0d5004609641b8836d06c60dd415e83b31e6a12841a0823c857b06c406a80b100460dc41b6836306c20dd413985651e6a0a3415e833f142d0af6003899f141e506c4e041b181aa02c4011825906e20db41b1836106ba0dd413981b11e6a08f41a0827d0942002455b941b13e109f60e482c9274e4edc2b182a30eb618e4808936704f9092e15e82e6847b0a344ae41b18c7e159412540e3865a038c27240d5804606c406a828d06820c2c4a840d5836208f41ae88e301a908f602c8ae28363008c0588363051a08f41a2829b0126016434a8681159e06c44f8434584e6114402c8ab7080627c211ec28d0162008c1b186eb0dca1ba411e84510126016455b869513e24e0c3318514847b008c05886eb0dca01941a0828d0dc216d44a640658d42019206ac63306e20db41b1836106ea1b6c04980d5209a392c7398cfd0e861b040c88e811cfa136c6f240d58c9e150a058c28d01620d1437080d4845b131c80c40b1845a0d14011825906e20d8c1b080b1149a09cc5218983139208f419f89ff21be0a2c1448503001508f62018a3b08a208f21d1c3711cb908b61a2802306e20d8c1b08455045a4c047a78a4d074a3974005422d88aa0d14370825906e20db41b1836106ea0ecc116909d1e6a292c4c189c9012628fc51d822b0ab634fc36083a2876718fc125d34707da092c230846501c7038c1e383b2845b19641164455868a1b84011836306c2158c2b2828d149a002c11683a584e6437c4c189c914761f744ff43a3885e029c1cf8f351aae0ed46a8434586c20b7e7ad8a5081ab0d84116402386c20d74517837106ba008c06a8a7505b7397411ec6a3047909761ae8a78847b002c3664177a13a18e45be40d584b2008c1b880b18d461d8a011c28d00460d745a7402386ba008c7ad898c80470a341ae80230d5629cc1b08f7506e20db41b183750df202c45ef827315060b6c4e740b180461bf4356836d06c20d741ba86db1f0a43ec06a402386ba008c84e86f70bba3cf41b1836d04e61bc453989cf131a43bc52e40239eb6008c1b0870106ea0d741b1836d0db602c406ac94103f205dc11e8682816326344e782731f0a11449d38a5d0162029c12e8a7281633e14a1584e1260d008e049837506ba) (ReplayFast.packedGroup 6 0x11449d389470fe6253a00bc29b002d030e056835d12c502b648e86f91eb62c1c4b181cd012602b44a580930d4e095486b8491115239742d3831f12b615f436940ad92c615747ad8b07046a24f40618939053602b416b894f1252169c30440c392c615747ad8b07076608d449e82550b5e169c4ac895b0c021a1c3128691018620d4418894f0fe2124c2d885830ce60a541c68379095e14d4866423592c615dc11a854b0aba101c4a5423586b224e434d82550d720d6c494862d0806441c16b88351066199c14a829720161f3c1ab843f125e252c3528317068e041c43c84c512b608d49928e11077a20443eb457792c60d6449c888114fe24bc14b945705af1a6c201910710661e4480082d72192252a201c1df0b4e256a109c2130e3d0e7e09390de873712c425684930a91084e1cf8f5b07ea084c2718b2d0ac61522109c94707b622dc109909d129624744ad855b0ad1084e1cf86a3024e1b34109894707ea19142a580370736100c3e08fb3129615ac1b189bd1036124c21f895b038a12b431c85a507a10e6e053839a873f3d6c2da40ed84ce041c2ad839f01d90af624c86ad0db6189c15e43b39eb62582149c4d70d5249b2125c6330da2252c1b080930d261a0448e893905360ecc14989590c02092c29a93ed06c6085c494424b929624740838c2f258247241b18929042e1a74967895b03b6092a149c5770d26462c2d1892f12b6182414983f7125115de2ba8577280a25621d9c29b129e236c2a8848f0e92175c1d9458f87be15540a893830cc6195c32e866526d1145e2a885168b1b125c15684208b13305c793458195c6155c01b4319863201cc18344ed811a3ce226cc4910b01134e2b5849109fa397426985a703c213b486c84d88b0319e43f0417d82aa05f219ec33d20e505b60b68ec8830f061c250454f89ba220a057c643015d151e214850300c110a631d944a87df08841f784288a8b4a94123454387aa4cb228cc6b50c4d11a62f685e501ae115a047c6dd263221cc7af84930842023c00cc01908d10d0e00c834288ab006422a45038032153a04ec0190139140600c872289f7006443e4249803209221dcc019077113d600c885688170064205431980320c620a5c0190295138600c8502830300640c0447f803211fa148c0190521122600c8c0c828700640a144838032223222cc01914450a1e00c8286876f0064950437780321c4a183c01910d109f600c87da84e700642c442278032089a126c01910bd088e00c884a83430064421417d803220f20bac019208d051600c88208157006440e407780323fda030c0191001017e00c87c880bb00643de405b80321ee202cc0190f6900b600c802c80a3006403b404980321c5a00fc3dd1515006e21f8548803300dc02c835d003e01444ce8851003600640ab805d00b606dc0244059803e01467ad86fa8097112c367404986c20d8c024404785c20cc40c440459d221924738401f80ba016c0db8019003601640ac801f008a14d47af885109f6011429e83e7117d011601b801f00be016402d8045008e01c4291890f00a22cf4428801b0032055c02d804b008a011c03089fd0a821214463827d0e4e06440be837680a3157c463401f89c213ec4288009003e14f445f89f30e1215c200fc01f10a2011c00485a700b214a428e805f0282191400d8019008a237c45f869702ae01444f98223118e21fc13981a1014e05e466d401f80b21474270801b00320fd40ab8501003d017e27088f280b3017c02d801900b2028c055405980be0164023804505fe13844f992f681571384244814506d1017e1ac803700be02ac022804705fe02a442840ab90a2011c02288a5028e0b4432286b9018a0c3414688ed049a02ac18081a9018233d202fc4e109f60c1c02f8175115a1c1445c417590a20114023834102e9017e27084fb00ba016c02f806109ea21c2183c483008a011c183851910a2017400c81f904ee485c5e8806100b6017c2448b5109c213ec022854b114a0d040d983b710e2219c42d854710b10ede1db845889c30d84428805d00b600dc0db899d003600641b1835d02ae012645281470092237c9f2889880930124022804709c2377c0c88cf68a330bfc01b44e18092011402384e08a2b18cc21444fb8a2a3edc28a8359113a0d6c442835d121605145a888cb241e1d2c43790e1106a402c27d83f711fd13ee00d80190b4618c445d84fb02b24d2a28acf5b1162214428a814710dd145624485191eb622142d388ff0c5222c428a890b0d2e21bc4858885116221441b48307112a0cf437789970f5a152c467873711ad146624488511eb622c4442886f028e30a428ac99d06c223fc9ed889c89eb1c1443544e19bea34240cb8e448913086c14086371f350c1e3548306875b14dc36a43078092011c183434f8c6e0eb2183c307069d120e02580490c624bf222cc04b008a011c22c447589e63ec2234c0f508ea055a232ca1f0ea10d0e1a190ae88ab210c210443b8c66146220cc62d1051100e31083db08d210ea1d6c60d100e14342d3884d07aa204a195c151091e0a6c03286e506550e4e11b8188857f13a424882bf211909fe73981991c4901b606980df08fa18d4036806f01060eb413f422982aa08a21c7c36f1cad038e2fd868b0b0501d6037807300ea038a1a1c3930a9d00ee0f08e5c803f)) (q (ReplayFast.packedGroup 6 0xdc21f82950b4e29cc5179089020e297a00fc01f0496068c1ae8f5b003e29e43518fd90a960d842d78215035a28c41bb868721b628b20d6c1a306ba3d6c00f8a79042a0d8c4e68721035a469c413900b0b4e257a10ac3b3003e068c1ae8f5b14f216bc52b86010d0e0d845158363139a169c49d8a730a761eec1fb41ad8d463f642a585af140e0ddc34490db14c1007e1468065003d068e146806586760dfc18f828d0345007e00f8f5b0766072a00fc35d1eb601940d6801f06ee2b2a00fc1ad00ca00dc1d986a31fb2152c1ae8151042a43dc3d5871b0a260ddc00f421586ba0d8c7ad837713c906b601b83b30d463f642a5836106c608540a881ad1ee20c9486789c4842b01941d9836106ba16bc1b1873b06ee28f456489df05361a1c9fb41ad8c0a0f741d640659eb60d8c2d783610d463f642a583b3006e0f040d686670536085403283a9139508560d6829b0cb63d6c1b185af06c21a8c7ec854b076600dc1e086050dda436c40f89c71ec21cd449b41ad806e0ecc3518fd90a960d841ae85af06c60a3412a81ad00ca1cec17589e90d0e4fb410a860d0216134a175c1ad042e2f649f687a70d0e0bac522406586c20d8c7ad89eb148e041c3518fd90a963d6ca08869d0f4e130c2d3806515d50f061e08a3913b2431c54a43c1878227149e08a3487830f044ea89d10d0e01921e0c2170d3a413c2d38a9286ef1a8c7ec82550ace134a0d1c915034603741bb43b38d4618cc146860b0ca616e42db847f0902012440643b1923e005a1c8c6dd0e8d01f6240807c83470c5c0d1438d87c610421a5d01d0c450a4e37c892c82fb04dc149405d80ba05f218ec02b08510c3e1f2918e85df1b7c2c6411189220442174c0c712310b5e30084a885870cec5ff407d81b201f204dc09b0bf10a5e282850700a109ae07f8a4c84c729445328a52821f043c5de408586960212108c3090422235211ac1150236127407885e684272e9436f86dd11c5084638381f68413113c1358469088507de39787c714d104be0708fdd0909033609780cd08dd07a6174859a800b0f0400241778626082416341758a0e23ea0b0c3d508f201420a1c4d70999038e3228422818703741e68413061e47943a285de80ef01fc1314075842201da034c35d06c205840ad823501c6124400b8f5b0186094c35686db004601a42b3870100021334150807506e6430488781e91fba430400086db0d5a133415182a1028642f427f817722f6020c2e14143892243047ee81750a92050c27f8b7f094e45ec22c81e1887a0fa20a1c4ad0722050a0bac3b7183212aa03ac2950a9600dc004837f03c209dc0fc9229161e0bbc0fb8b0280d3114435680c304a63f64011816102b608d4071849101263d6c01b86db04260de4266857b054601d484e80690762045401280b905fe43040ba8b9b1f95084e0ad803711b63a0484e8037042625942aa8ae314861874533423581c61244356801701523f6422883611f9642742ee8a010af5084e55b8ab51476187452c416188a2158c24886ad0db60d741b08501276e427426e857b00ea0ec20afc1471165038e22880e3276e158c24c86ad213a0d74280815f06c21c620afc4f102be0ec2071c0e30d5a4c042b3835d26021b6c26940e39eb600dc00b80e302922b9c14b8ae281c70584581812709222b9c01b90df08a208d450d8abb09c6176c2a48d1120d21f7c1c68af50fe2038a0b0c0c304a600dc35686db0426124409389bd08a2397483e831d063e138c2be85491a2241a4207841b0b7e18e41ae808b02c2008c1b985fe852f08d42fe80c3024e437c50980b504970d7453342358a6a138a109c0c3006e005c5718c3908a20d7455b8a750aaa085c1a0904e81870d8c06141f795c619a453a40c3818627c43198fcb03ee00dc00b85630ace279c4ed81490a76176c3f1900f06c20d744e490e91399030e061836306ba2732061c0c303ef3d6c1b189f4818700dc00b81470bfa0d04061854b0ac6159c1b189e713b60f7c29d8f7281874274385809308a20d844dc4017846a07dc49481cd04261ab402f80c3127a005c4ae8f5b0b6a0c5c1a990d906c2228449c817727b6256a11ac213039a017c06181410e9a238a109c01712ba0734005805f0fca0eca033c2170ba5017e00b8f5b160e00dc061893d03ee24a410b892f05320ecc3448f5b06f2005c4ae85fd27da16d429a805f128e3d3c617856700cd017e02f80c3127a07dc49482171eb60de449782990766005c4ae85fd0d124fb429a858f014e253c962894b0ab61bd425a405f818624f40fb8929042e3d6c1bc892f0532401c3d4900b0766005c4ae85fd0d124fb429a814111b64d1c9db8213128e252c4a2861907ce017c40d863912b507367ad8017160d019e1b0894b0a96253c0338938815b055400c4017923a3d6c1d980ad12c60d8449c80c3127a07dc4948217039a005c4a583790d42041c1258403259d07de056836312c5005e056896306c224e4061893d053618cc36d891d0766085c00b895b213a1aac2a585a312b21a1c0e6894b0d420f644a793a9128e18bc05386f504be05040ed84030b42092c0fb8f3906761084892932d0586293c8bd9036839b0ecc00b895b015a258c2d189590c0215d4061893d0c66247422893a70b52251a00bc0c3127a02b44b18361127218cc48e80171296) (ReplayFast.packedGroup 6 0x157456942e385c604d42be426f87f62a2a104c20904dd0eb616c84f9107e028a06ec0dd03f10ea62b88abd1db9081e09b8206871f4ea42b286ab03450e36352831c87172f8c1c68bc8816b3d6c528801f149a12cc36c89ff003e2934259800b06c60d742fe89c9145e02d41c1c5351545093612685b0840f432c354860e81070d5c2b6402b8796167410392f5010600ac2cc406780ce024a1becf5b15b9097612e881e864b14ec0a48fa70a2109767b0929c812b0dd401240679eb61c2c56e825d1eb62b741b080950b6a00dc385814700ce42741b18afd27b62892033cf5b06fa16d456e8069006e051c36b83230e162b4c1b08095020e1a4c00580a90392019c2b28ae702b60c9435e8dec80cf3d6c56e806906c216d42a58037012a0a6c0a3870b15a6041c55d836300ce28921becf5b15ba0d8c7ad8a250e163d6c1be8a7915ba16d4000803706c242740a3809527b62bf21becf5b06ba2b72195c5510d421b4419586e306490dde06992c718390cb614c8685101d0c9e1b189cc864b0a6c2478b370a2e123c9e74313832a3922172c2e51a1a063c69f42e5831a066c76042c58332066c67842c188c62a7a15fc317037d04f609e86cb25250ad62658518853f0c3483d424f85821082105d0b11f6a0dfa0f4c0e10c9a0fb49ec41a386c6114431f83ed268e14040b884e5064e0cb20bcc38f1d01050e4c480a714b5037613b841717a1031e0638274817f0b94299405d853e0a3415a805d03460a7c0088b75067222f4127860d26564b8c5cd90a30c624a6c04085c100260f2c241405d851a0f5c0d1829f00222dd419c88bd23621b7c16482cd056a04f49af805122ba462421c84c9249a1d548da945903d2245c94d835b20d6074c1c5805d275a005c06e8eb71a3602fc75540dd96264a142c3806d82f2040a026cd6b0322336a008c35b1fd20d7403680dd00220a7c0e4814305920dcc0c0934b009a4bac28e82c482ef0c541898050828701b41ae8fe900220a7c0bb90b7062a0dcc23f814282ef43040bb406d86ba004410f829f06720c9423e848123620d64105901100da15bc2a482be80db1b7c14f801101ba082c10f832501c211f419c8359202201b415f85230c990c96105829f064a45ec0bb432584160a7c10f833906b240440088051079a0f1c23d84e90ade1474846431b84ee005a105c3150731037606e831b216d050e2a4818081bb0c1c07081a280230a7c7a883d3053e0b2409e82cd0416014406e80e100221b7c284843902861d547f482c5802e0b149424311820605e40c1934e861703642fc429185224caa175c4f70a021152154c30b24a5091e32289a884330f0c3ea855b11a1083e599864912450766682819d1bdd06162c48dc3030a32ca0accd2f0c92350a012c05f01b207640518025041e087c0ac833904324c3c309865506f5086606c80a3004a494c1bd41d9841e087c0ac83390cfa46cc02f4159a182017c06c821f24d60dcc946820f0732056401380f720d207620acc05f01b2020459e8158841f4a9c02f4171a10241ac026806f1715040e9a88b1d198a064c10c405f86ba087c9e288a31eb62f3c5cd91a3048e1b7c5728103041e497418b835703c60dcc98682a90d4a1b241cd8465157a22d402f41039eb6087c9e2835915ca228c5cd91a3048e0dfc72e835b222609ac8c9810322622b3a081c37f21823f740d3835b002e00dc083810313e22c14316855d0eb238c40b88c6a82070dfc2cb8ae51cba1dd41e885bf11ba1a9432482a91182040a154c227051f0cd421f416d8db614520b1c3050e82058c0b6406d8012005a030c4b11eb64b94030828f120215bc2b684e300da2b92147c37d070610fc36d8061096204ec8bd8fdd21820edc21283751eb60df41c181cb06ba056c61b93450c920a3c26680eb06de3d42147c15b0002007c843826d86de043a030c4b11fba43041db837506fa018412dc6f706de2e6a030c4b1027645ec7ee90c1076e109497280d306ea3d6c12d8901039609b422e8ab915ca138c46084af071223646198497212e1d94030426d884a072c9d68f331e1a0fe43248a9a84b712c409d917b1fba43041db842525ca034c1ba8f5b117a1cfc7af93ad0396236460b90b51e4d07361369244835b096c9b241aba392168204ec9bd03560a3c2dc836f013906ae1af85a7237206b205bc0b70c6a115a04ec1ab0c1a0d642d7828d003e26f486b85b1052e0aa418885710a02140c04e41ab8b720d6400f8f5b02b626f486b82970ada23040e68549094e06aa0e6c58503990a7677a8f0104ae350a147c30d051a0dfc8608fdd02760edc8bd8b75286d0856251810e84030e641b441ad862e0954354829d152e1d7c10041a3851a0a3a00fc01f06e60a3448a80e125ca222a032c29b042e18a40ef83f727b642243fe81970e39007e1b183b30346274c1468065006e06b41d9801f0cb2068c54585a7042a0d840d183b3146d085634e8a988347169c0d6836106c6007c32c86a31fb2159401b821503462aa44ed8ab50d3a28ea10ac28d00ca0854301857507b6169c0d68363003e19643518fd90a960a3421f829505d6085c4f089ef0ad2119c48a42eb8dae401c3d4937b0f9618bc4f7424b893e0e2a10ac1ad06c20d8c00f8659006e16bc0d185a714922b344f6869d15dd06b61ae8363139a0d8400f86590d46)))) (q (q (q (ReplayFast.packedGroup 6 0x23041b0811a82430dbc11340eb897e09da063c415041102ee5e18ba902ca2cc2058cb5707a502be14681be811f02145d4403f8abe024c38283cc806b005c017c02f007e15c41ae80eb005e00fc2b883610d460d8c555856b09260dcc23581c5003e002c52682070a9604ec0db80d901a645ec1ba81a7006a118c1b780af03ca023a057c251015e050c14e8341006e029c1a340af939a278c1978975020e0d04716408f838622cc0a389f11f561eac3ab8f6f283a067a01ac0eb005e00fc2b8801f06c20d8c00586a3155615ac249837308d607145268207027606dc06c80d322f60dd446983df02fe006479c836f006a2c8c03e815f17ed00fe09d81b701b245ec33080b1007e02bc075808f092600bc8208aab0ce60dbc0ef40b1815e03ac0478493005e2aac339803f040e04ec0db80d9017645ec16886b906ea0dcc1b78b2306f22ec45fb8c230c920c02057c08f005e159401f813b036e02c405783688163023c017856507da00fc09d81b722f6034c1b4870325e1023e01f80eb005e2aac103813b036e036406990c122f60dd41b9856d02b60dbc00f836100160d8c59181f7149a023c17981c507be0854235408f80fa109498982c904460a8c95c81e50976302a03ecde505aa397a01fc02f255603ac0178aab06b204ec0db835b01a6036401f8493011e18d403e81550a3a11ac7aa865f0031023e01783ed01d60d6409d81b706b6034c06c803f22f6117c1c4851d00fb0dcc1cc836f096900fe352831d05de0d742b683ed087e0aac114802c805f03ac09d81b701b2034c8bd802f06ba00fc03e88c1011e1a9431d82ef08c21f0c1f1827911b1023e09d917b036e034c22e8fdd16be0e2425b827880fb034c1ba83eb06b60d6406c8bcb0e7a4c641c686c51eaa09048d1403f806e00fc25184a4807f00bc075813b036e034c01f917b01b20d7455e807d24f2023c19a86df08d5023e46c84a704f210f40f0808f015b0dbc19c408f85560aa203ec03f01d600bc1ae8abd0dbe081c1ac813b036e03648bd83751f7e236413c83e500fa130c1358acf020e31ac6b6816b1be100fe01786df02763f74249803f07e24c641dc84a704960ed419a9144807f124c075802f0dbe11ac05680aa805f03ac09d81b701b20dd401786a304b500d60e18bea805f04ec0db80d322f600d49b3815b0e7a2af401a8473027606dc069936722f6056c39e927920b6124c80e81af01d61ae406c80bb06e602c4107802f0d8a11ac1b484dd011e0abc12983fb0822192425382b103de229c65f8129018d00be1078037007e0dcc0178c5d18d632fc65d8cab006204841dd81ff236e419a017c03f0d720dcc017836f049a04940c281831b7637546e883bb05d106160c28f211e263c9425383bb03fe09bc7d1424d9ada060c7184125824a04846dd420f86ea36c4651818306de3c12058c03526ce04ec0db80d322f6056c39e92790926407407585b106de02c20f7c9071e2902c604e867306ea0d7c17683790b0e100c219403581d604ec0db80d922f60dd41b980350dba21cc1dc81cf1796416c10384a701620fcc45e824d03de2af410741ef858a293401b836f04de13d4212403581d604ec0db80d9218245ec1ba8373098600d436d909d003e0d841b18f4f040e07bc0fb8a4d08fa399473b810585aa37c201ac375027645ec0db80d9098603ac35c80d301760dcc46088d91666248c4448bf91566129c13c803d040e205401a81f7006e2b3c7438df1020a0efc08390308987002c460820e858b156416244a5894a0182219c5871a923c94790843313b9037e07080de897709e4297426f9c623c9478f8cb3020e09ba25ad16d21820dd40f144b189de00da254c6df0dba095480e80851731037e06f80d31855127e2fb93e885f30be4366449d8ad605fc0d542b386c21c649db41a38aca068a0b7ca81056605ba247c0d309d5116601b8af113e22adc571845914e90b164df8adb0ab62b0a0ecc8eb058a0762241c4831caa34640cd8ee289071fac48143c184360f0222cc6010b1d0e1e82d8a8a85430a8c15081a1070e1162240c53713ae29542c78a8888cb00dc4a48969129a03b449442a98cfa0ab4448802c83bf141c2498465055212ba07cc2a301f103b60ef862901d911fe2c0847f08a22c1223fc03715c6155455b447d915e002c980846e88f7072c109446f95c615345674267956e2be44f88267159d0eae1d58a9c88d318cc011865285bb104455b4225a36609e20c5c2dd03163a02048c225012111967bd854488c7149413e401b9eb6006a1cdcf5b073508467ad821084d73d6c13544579eb62a9a0f3cf5b03cd11567ad8b1284c73d6c13144539eb625ba221cf5b121910e67ad8a2088533d6c9de44259eb6421a211cf5b27a510467ad845285273d6c14944039eb61e721fdcf5b0ee903fe7ad80fe83973d6c0e543799eb60de21fccf5b10d90fde7ad84ba87d33d6c2b943df9eb625b21eecf5b16050f6e7ad8a1a87b33d6c57e43d39eb629e21e8cf5b15a50f367ad8aba87973d6c4fa43479eb62b02197cf5b13f50c260fc854f031105fe36e849f16ed055e36e84dd02ae1474197417386a63fd2042cf5b06122354382808482d305a45c78173163105a60b4817f1629084e80e821280bb0d1c02e43c7975605ec0bf8c58878318dc4038463213d0ece7ad8b0b1eb6) (ReplayFast.packedGroup 6 0x191453b425588720122128d437009109363288048849719142144241902a0122057c0af009108de995804884531914587422395b2012210ec74b0091085e3c38048842b505c024420f860e0122106c5af0091081e7f58048840b154c024420184c201220fbc50d009107be996804883cb4c0402441e38c8a44ea0f0c64523c9077e8f7804883bb200c02441db909201220e8c255009106fe7ec80488357169c02441a58c9601220cfc6370091061631a8048830718cc02441758c6201220b2c60d00910586305804882ab181c02441518b7201220a7c645091905361408048829711dc02441418c8a171209ec653009102e6420945122ed029e505840504f1014608d811d00d626da024c0a706ba012401b8051014e0d8452683dd065629d204bc373006a1b32024cacf014e1b6c01b80510a160f742288363009204f45a7836109fa3974873835706e60dac171809711a602e4212816e827b0f7409e86e9014e0d8c228803700a22adc2c789f08093029c1b18451006e014428583dd0dce12040248458827b00dc028850b08fe0f74082c151020902c636d80b082770f1c5ce412d89360eaa07cc49701f104167b883290b9a0d52080c12d0ee502c6305821c815f182c30b40a7960a00dc02883dd002e029c055c1490a76155c87240a78276005c01b8a4d00a2155c37c83dd0a76052459c85d1103e02943db8a17016205d41ad8acf0d860592052c5570b8e172c4644051806e029c057816115c6014479c8acf20b6152c0a08541185e2adc1ae8a7506c60f844f8405180a2005c0a5813d07ba02940498681015e00dc17e8a74814f02940804051a2220144052cae3092600dc05283230b7a058405782d106ba029c79c852d09de02ac5e5812103e610fc1ad86a5123e1192053c0a506622b8c052815502c200dc00380a7006a0dcc47d8aa3252213bc02f40a7800e029c3388ae309261b7427986ff0149029e571828f014b29d401b80a515c60d8c26086f90d72060c387883b02c22b8c3518acf042e02bc14d82d1087e2adc47288e104ce04140e2862f014e18e40d586f504be0e040a6814f03ba1c520c1c0a506c627c2052c077160a02bc14d816107ba1a6c5678037020e157400b834121d2051c8f18b670f5620dc16e816503b61d5c32181a5000e02949fd416182c22b8a0bad015057e39720b0c0af02ea01a41ee901502c212c42714175815e05d427e86a7030643642124183830601a4582418382ea13f4353843f052a01a40b085610a9612641ee8183106620c43c882d715e2169444d8af883073da431582dc82eb01a4080416180d20f7480a82d102c23d2438c87e082c301a41ee9015027f416c59640af815e29341b0813e82972c841ee413f949a435c0df40af815e2b8a09ec3dd0c02143c0248af0820b156c55b40af949a2b3c00b83610dba124c0578a17006e2c142ae8699020216c41528a7516c60d7c4f8410180a22c12057c673090e06fa04fc00706fd016e003801480b30d7426086a3056612642b18205213a13c428083c880a324841ee40498c223d141cb818300920744028854108de02bc24b849500b2016c281809f084e0f548e8878311460d2408240af8092060c028854108de3d140e88f47041a0e5c30884ad015e169414b86c522a60284187810103ca28248e280d7020a0bbc0f1802d0c2a4ae2082c01702b615ac48f41019e8a08341cb84ad015e0a5c05086c50b4a01440c1813d0092150423781d10be6016c23884dd05de040400b8f770ad607dc5268bf9020a3992057c397095a3d145d78185009201441cb84ad03060f5c8a68f45175e150423781d11e8e052c057813e829717cc02d840d09ba005c000891e827f01240c1929313520e5c7a2813f0cf501467a281d1050e4242024c1830092424c1f18f45041a18440e8805100e6170c31d8579002e05842f883ef045e052c8a68bfc82c319d433b819e80a33d140e8820d072e184494981610296027c9d140499e8a08341cb86110b6601440ba806b00910146028816101424e8a0bac39702e9070e33586cc833f3df40df41858d5606fa0c1c18300d206fa0c1c397248104fe36d81be815f18e40df40238c764bf2003c28d06e20db40118007015e2a3410040af804606fc003836d050a0a0c14b8a8480ef02c453d4075a09210641e84007800e008c0574007800e01d4146803700460db41b8837508ae005c13b8bc500ee06cc11b8385027e063415d8d76800f0e8c03a828d006e008c1b6837106ea09940c184a10ada1474003418387463e1492789bc800f115c00b8393000d059620189f0827f34740c68e58800f0e1400388e905762d2c0c88d1c80eb05941bc821f05160a241b6837106ea060c14b878d067221dc09f807511f5060e0b2837905160a241b683710306028c7ef82970f19060e1bc821f06b20a2c144802306da0dc41ba82970f1a061419c87a1202230d40c1418586ea0dc41b6837906b2087c3c6833902fe04fa0c1c541030105961bc828b05120a34011836d06e20dd40c28183043e115c3c68339002e03940c482c3261a162c0b2418386f2087c1b68371030a1e3419c826506b20a3401b802306ea115c0bf8182830b0a2c1448296830738ac15c810282ff1c647c241658a3a00042b684e111f5057e89783d082870f441e680ed07b104ee1ac80b0824b)) (q (ReplayFast.packedGroup 6 0x43047ee90bd00c217bc0ec83f9072e09b4061841f0282039a093c0ab10e504161b980ed1eae12aa076c3731cba00d2055c01706e60004055836f01aa0b6c00b837901aa0dd401b836900ee051c73486491cf64ba44de40d5813a007c1b440c99cba15c2055c36f002e00047ee90c106e60de401b80ab019207d4974884f06c60d7c61a807701fe057c0a381071bc90326055801706c60dd41bc803700ee051c73486491cf502d61ba8037006a4b9426880d30192192421840ab802e0d8c1bc804906ea086c0b282050215029600583d280cb1b7479c8065039e0fcc2f5887317963ce436e8017006e029425f8b3d047e485c3a0806f00d60dac148800b04960f6c1e98bb5120a051c0ca8d02814b0db45e58f39002e00dc05a80bd06d6247c03c80a501fa4aa40ff80ab04f60f343c5855f138502d60e7901b014b2f2c79c8017006e247c60f80ab04960f3410a855f2091019600b80eb002e0de401b8163130a063c06a400b80ca01a4052800b14ce041435193a914b2297c01b836106c602d44e680ed14e618e484e843f038a1272082c06500d2002c52f80a514ce005c01b800100ce06fc84e86af14e60c9c51780ed03462962005c06500d21b6c0558379002e00dc0a381050016060c0938001012606fc84e905b0d5e068c1b1800702920dac1b78165042a0a740458a4f0a1208d41734149806e3a040d78f8520d607c47188d490b0e08ac08389e0824f019400f800b820a00dc00b814700ca01a405583790016019c35193a9024e2844507836106c627fc1f089c0824f17f4344833d201e20ac1c186ec820b00dc00b814700ca01a40558379014a056c5098ac705320d8452190e90f4e04143c8801f0d46049c17c90fc820b000404982fb1d020dac73b406581560de40528017006e04140328a6711b62ba48398707201e299441c869103562b82032c017014a0de4055810500ca29ec03b8a65029229541d3881f105a1a440d58a728293019403b81ac80cb005c0528379015604140d880650292403c41583a7035a2a820a4c149006d06b636e801720b6150400084e30359019600b83790156029408281b1006e051c36e806703b61a9c35486a514a62bfc19e8065201e100c41583a71542416c29c857083b7019c2fe86dd0d1200dc21f929d201e20ac1d386ed154214d41f3905b1e724b0427184dd003215c4441808d071506c601b81470d121c1c5329073201e20ac41c83a70d2206c434d809d0356292a0d8c69114ca1c1c36e87f70b8e1bb429a84e30362416c0d6c1ad0ae106c60d58a98820b00dc5028a13143a0a94532809d13fe43a434d829b201e478c4158a0f041a0a3450a8b6f141902ae2a580a5002e00dc05585350a7a04140d8905b1ebe2a2c1f6855b150d06c629a854b002e00dc1fc8ac71182156c36d83e9035a3d3c0334105802e02ac29e85350a960de40528069040204140d883f915d24eb438382b883633d2c0d841059426286450640ab8a960de400b8037015601a4100810503b628742af8a0e83b74eb42a581b1806e416c5968a650361041603480a5020a2ba43838a65000e08340ed88c2820b01a41bc8017006e1b7408281e51439041636e8707020a2992100c0690a96029401b8a6714f601dc36e855f14ca2964082c201041a230a055c54b014a00dc0558a6714be15742ad8a7b14b242740d140ab8a960de40528017006e02ac2ae810515d2287455e86dd03cb1a240f285fd04ba1bb20f2c037040206c655083a7103e3d840a4c735217227dc1af8a52820b00dc2ad854b06f2029400b909d020a284c0d18a0e820b051c19e86890a96427436887a90f4e403c805879110561bb42e385c90bfa07940df80930d1a1abc19681b1097a4df452540ab8a9600dc5638a110156403c41583a7070d02ae0a39072814b005c01b80a50db601a41bc80ab0a9615542a88aa91422297c3448f4f00ce08042008a8b201e20ac15940ab8156069c1bc80a500d2142c0ad80170a7600dc0a481050002019c74a8e81000e09e41418233123d041629d8037020a007a055c379014a01a400b853b006e02ac082c5fd020a281452f8689064902ae285815b006e005c0a4801f000205e2052c017006e0afc05585570e0e1c1429d81490126281404e8a2f014a1d3a15fc2bf06fa0afc03b82c314390afe53d82bf14390b0e01b801708a614ec0a4850b067a041480788c110560e9c3b6924115420e5c57b42bf806e005c229853b0292142c19e8105201e4eb441583a715420ae600381da840b1b740f4410b821615ba0f4c21b050e08140f442b789324f448d442b38c0a4682053c645014d0126254804881bf037c02440778c8a01da157c46900910aae1d6804880bb017402442a9878201220f4c1e9009100ae015804881cf039c024401180220122153c43b009105b60b68048817f02fc02441ad835a0122148c291009102de05b8048813b0274024401f803e0122108c64504210a963228456853b150c02442978632012214ac42d00910a3e1a78048851b0e44024428b8e420122144c32100910a1e403804883eb19140fa428585b20122141c2a7009102c6058804885030adc02440fb8c8a03ea004c0090091042e085804884df30ac024426b91ce0122133cb75009103a6074804884cb191424542618c8a1e0a0e3c645038d097e45e804884b7) (ReplayFast.packedGroup 6 0xe601b8005203a056c9b38099097e08cc11d8245110603dc1b58123005608fc0fd80330062000c3808017019202a2018cb45019600e45a08649055600c201cc2c125d6507a018c25f0e5a09ac2958fff0d6e129c766402b86d60914002823b047e407425f809902b6005c01b8031032a064401c80cb020638ac552817b1c82148c9758e3d0c920abc0154039806e00c40c8801706d60014122823b047e08cc04c815b203a147429480030e0200ec0bd8e291c4200e4706403b848a00140ad8233000614a401b80310322005c0d4809906d6048c11d901d097e02049b38b291abe07fc01d864916562a7c938844707ea359402b8d6680771c040264031802e00dc0d4800501320dac0918245047608cc80e84bf26ce056c018817b1652040c66781ff0a52000c380803b009b07dc025c369013a000201dc0810c922cac54f9271088e0fd466a805719ad00c601b836b000a091411d823f0466407425f809926ce056c018851d0a52000c0268d331a7a348c380803985760a94015c1f722420da43c282d1005500c609180cb020638ac038803103fe148c9758039032633b4324824d04d64d6c6754039836a3554324824d04d604041dd8d5080573fc40fe4005805600ec032800506f200dc025803900c201f40c5827900ce107492088c1208a0b6a01cc04b005600ec0328005006e018c13c841d007212fc17f836b00ce11b447d40398072001411d804b005600ec03280170db608441b5800b00ce011472e87ec80c700e4002823b009600ac4ab80168073012c015803b00ca001400b8063007212fc1fe82650db623042cf8066807300dc015800500760194031807f0096005c17f836b00721612025c02b007601940028017006e001c025806300c208cc03c807f839649cc241407980c602c42098223275a1612031c41704f1012e015803b00ca001400b8037050e07bc10a922906d2061417f82f1013a4eb404284551ce2341c12b8e648077152c03e8005048a08cc01d804b0db61c04367404b800a152c03e8233048a005c054803b00c601e4555804b0ae101e600281e12481018e0e881a50d9d00ee2a5807d002e02a4047854b00fa005c0548005047600ac4ab80630dba146c33f861b0e0200ac2a5807d000a08ec01b84bf0bfe005c0548077054a002c824899700760f42031c24504f2103420e80a124822aac2b5856d0c7e026a002c02b002e09dc0028063002e00ac13b82e100ca247c1b5800704f201e4207803902964eb436d81bf06c208b45b4403980ce00e416d8479275900e62a58067007204944608f4f048d018e015806300fe152c00b8277000e019417082790c3201e4104840f0cea1b6c25693ad1182007412a407980f6023c0744063802e00ac13b803705fe00162a580b300fa005c05486b9005601fc1b680bd018200dc1708079018603141b5806311da03f481e8893032e033c05c80c9018a018c81e8893032e0db403c836b01fa07fc47682e101521ae405e801f0e02044c05392a9045e0f141fa840f1c86223c15d8004817340f40cb8441089608bc72182bb017209d40dc81bb04a6422c60840cf80fa005c054802b06f200dc1b0809d06be01dc05382a508060aec2e78e430822112c11740c3802e00ac170807d0152030406780c309b605f426f40cf84f200ec067856501a2038c30786a90af9034604e828f06d1033e2b892a9003d030e00b802b05c201f406080a9081e2da439940c180fe01f40158017006e19d436d86dd02d20ffc109856f01522aac13c84fd0fa62ee44fc407f80fa00ac00b807f0db61b7405d856f089a02ca03fc02b002e247c03f807c81670db405980a880ff0db400b80a9005601fc059c07b011d02ae72e9049079e0f42047c01f013a0a1c1b4407f87aa02ca03ec02b06f2005c01b807d1c96051c052407d80560de400b803704ee01f403f8163036606340008b99013e0c3401d91aa80ff034425f9129245201fc97c842b0db6303c5cc844d04220a1a03ec02b06f2005c01b816f097e02940a38b9880c300ac0fc801680570dd41bc836f00fa0dcc01b802b007a066c0ce8e731cd237940ff80c1026635dc8bd8031025239ec21a86491d0a234473c83c31cfa03b4568402b86f20dbc03e80610156005c1b980371a6e34bc67e81ff0332339c0998cd322f600c4094816b019e05646a18c3d04de0364107935b25ca35046a2802b0d82010410c407d8156069c1bc817900c202ac00b8379006e0dbc6a481971c6204cc9528bbe80c302ac00b807d00c2041436d86dd011d0186061806101560dd408285e10bd217cc36d86dd027a079c0a593ac820b01f406992e5002e0dcc1bc84bf06de043203ec0c301a64b94055801706e60de401b81d1097e06ac10781510266123c1b78c03177e09fc60081cd033212e4a18807d147d030e03080d325ca02ac00b837300ce3d5c0e18105021e030c1ba8044821f0dcc06992e500ce3d5c055810f221e0ddc32093ac821f0dcc06992e500ce3d5c05594451e9e3f7427d88c0820b0414a228f4f0421041688783770c820842061d17b048e038c20a844f0a721aca030c06101a60dcc06192e522a21b3403340c380c2034c055801725ca21cc85e874522a212fc0df88c111b101861bc801700c20dbc8608fdd076e043a030c4ab024e04140558379002e00dc33a866f06ea))) (q (q (ReplayFast.packedGroup 6 0x103c13c404d808a01340168003005e0dcc16482cf00a600d43f0806680a72a140f1837a809b00bc1ba802d04be012e0fb800a808b0dbc017c02d004e00dc17f802f000e012c02680670fc2005c01d88c104220ff40638044809b0034026404b801a012a027c017275a02ea025c02d006e009c017804b009b00b40138037002e238c1828b7103262e3a025c03705fe12fc01fc161041200fc0038241040e04f41ca839706d202dc0ba809d272900fe36d8209055d00be13c81cb038100b601687e1004500b636f8037005a00bc17f80eb002d00be04a802d804e0d7446086df006e0dbc17f84bf0761009e0e7803f005e0fb41f983b90dba43041ba8fdd277e048400181a1005a1ac415e8203236a013c01381ed093e0da2016c12100060fb41f98fdd06ea01341dc83af005a014c889402d834217ac2fb80f906e60dbc016825f058e06f40e981c6805f012c00b802f007d012e026804b0006089c00e800704bd012e01f836f06e613d201fc04d07da1b7402b804b00a600fc09b811b0032000a025c5eb0bc600dc17f84bf0262012c045836700ce19043248c1f0e3d015e02683ed0bd6178c36e803700ae0bfc0988fa50096022c1b3806f00ce190432486b116ba0ea202bc04d002e0f9c1f985eb0dba00fc001805704ee13d405182e300ce077a02bc03f00060e74026836d00ce097a026c3ed2036013201fc6dd009e014c07883ed07ce00dc01f835722260d740f98abd076100fe1f6812100ce00fa02ac3590005014e02780f30dba19e2027c3f3077200b402980550006080c08b933500e604d4027405586b2014e1f68fb5023a045480c90b100d604fc59e8053002d013e1f383f303420b2c443839a809b0f9c527803722f60bfc00b86dd07ce293c8bd85e30bee17ac367891f05c2147c026811b157a0d942438002809b0f9c36e8a4f009a13642be404d8bc617dc2f586dd0d9e0f9c527917b04ee0134049836b06a101361f38a4f0dba4dac23692932312135c124822c8097406c12f403f802e089c1ad8359000e0dac36e8037007e0bfc24981cf045a02fc256825f00d626c42be8052807f001c828825f039d00f600386fe8077007c36c80048073019c133402b8266013a011c6df0056152c006800700be12fc01b803906b2087c04f802305fe0ce41568fb480470d640118039001a027c11c86df0056152c003805f06ba087c935824300ce0aac59e93ac80730034015854b012900ce01b854b01fa12fc172831319f500ae0038023002e00dc1ac86df001a0d741ad8001004a017c25f816300ce08748c9802b1a363adc755825708a900ae01b802b00da1282015d011185a21da014c18700e1008e1a690b706e6019c02e400d86a6003200cc2b5045900361a480028017000c0b9800706a605947ee90c10016003406a82cf0592075c33b80e70462060c1b4400b8006001c1a98165214605cc8608fdd04a207742fa822103ae002c070884f25d205dc06a8489059200a49b3867106d206fc2e08547090a04b479c856a8017000c1a98007173608da002c35d0007005c001801900460354000800502b600dc01580a50016024c94e83cb201e20e40198369209201d4316868f02221fdc0db80df007d00ce1e5803706c201a41c7909d02860b7a011c0050006056c00c901d03d100660018019006a0dcc72e80668033000c1b980671116006403389bd06d10066001801706e6019c7ab8005006e0d8c1af83a501fe0a9403b929d201e20e400590490c3e3da42a593430765000e001800502b6005c00c80e5000a000c00b8019013e220c07a8023000100ae00583da80330014001809f26be006480e803700620de42504019800a000c04f801700ce0c3400c802382b6407427986c70a420c2200cd0710009000e0028017005600641b58003014a002c1ed836d006e019c01180ab06c205fa011c0670196397432383d1132e0b6c824400386d600641b6802b000600149b3815b203a005c01b943b01ee00e429180330016008c0338e5d00760ecc84e836302e100ee01d8998806700ac0338017000a056c001802b06da0064a1d80f70072407401980231d6e00ee32488c4807314ac80d8b4880670dac72e802b006e002c16d83b280470f5406b80c7029d006600b836d000600140ad851d17760004294852700564d9c80e8649086e00cc00e811324be11ac2b8801903aa0bb4225808d004608bc2ec82d304b500ce002810902b500ae0b28005005603bc1a58183033e40740ad8369092619e2015c36b000a40740ad80030066001c0188017006e046429181f70a4202f40158e2b03fe09ec3c5878906764d9c01c86b90d760294005870d07b60f2c149862d132e1bbc1e8803f050a09ca01cc005203a000c0198007006200dc05e802b1c5607fc13d878b0f12002c3884033800a40740ad852903ee149c28e802b0006001c01880bd02ca4d9c00b8033069608bc0f7829d01ea2e140918b8100aa07fc01e8fff007204ec23580a880731b041de830102560b4422283af258a0da2019c701009500ae002901d000e00c401b802b019500c60b28209050e07bc0c2906a8057001c001800502b6005c28e8bba800700dc002901d02b64d9c04c84bf046608ec122888301ee0dac091802b047e07ec019803100061c0419981af002e00e429881eb06d202a4354933105ed) (ReplayFast.packedGroup 5 0x20425f80130942054c003820a806700bc0fc8f4904ee03ec5e8854104961c1c404402f80b200ea016c037008e21dc014c029020500ae0b98054803300ac00c8369001a00dc13180670126110c2118293068243a43408049201e20ac01682a902b900b61fb90dc8033019c002800906c6002a002c005003100ae0b98002804f2a140014025802e00dca1d8883248e0c440ab402180460dcc72e802106e600d43c6821f0159008619a86df06ae0dbc0038025006a0cd41ae86df1602007628e80828033056c007401385d6000a002c00d000a19c435186ab06ba000c00986ad000e060c04f8315046e000c249926d02ce0b32009c36f06e60b22002c6db092600142108155041a008c001827d05460d0c0b64005800a124c13e801300321d342998017095a00d401d80088033004c24984af0a3a06fa009c6db0926108413e8013003249fc29984a7002e0074127837300120c6c14b80db002900762498533288e222c004812f0429006624986db0842004c27b93670ca9004e15084ed054d003e0178017002600740168021098e0064013803300564adc01c860f11822f54042800f012500e613c80030922344426683a1044a1024150809106d100ae013802f04f2005c01080190026000c015801d097e247c46093ad0922344426684e708360a8404482688067008400c80130006437c03381be805f005c01680190056009c2c284ab217a1d841b088c0804300648a88017005e19bc00c8013000600ac016801d004e09e41128b69078a247c1ca840f004201ac09a80330a7e102c478402f802600ac00e8027097e005c13b82e104f2031c1b6807b007d00660098003005a007409b822d00320bd43074013801a0d741ad8359002600ac0168027006e23040288163002d004e1ac802d003a00bc7da813501e2101c01c8f590032164494d80128073051423a402f813e00ae016801d21820dd47ee8133109e00ac1b7835902360454078835700720ce2015c02d02660074015866f0922183a015c02d003a19e4016800306e60dbc1a24021805623049d680190a32117485e84ad022a133c13c8021054100ae2438234803b009c33a802b009a00dc46686db004e0074894804e803b00ac36f8027089200744718ba8803b00ac23386db0cea19ac0138037108a2304273802f0296007406e402b8db617cc2f486df005a009c4718ba9173e23049d684b3085e2c9c22d84d5174200ac5c780cd07ea00be13c847a805b009c01b802d005e4304022866b0db6238c5b88ba9033a230459d8aaf01a61ec2026d2e9095a014c2554045805e00b40018027008a01348bd92e902720b247f0837b00a7)) (q (ReplayFast.packedGroup 4 0x62000c01f000217dc2f68013052a0a2c001401f8bee17b40098295003d004601080028003004c003800f015200040088266803f17d42fb80130095007600c801303a1005600f80088023004400c401380ce003400e80150926004c36e809f062e000c19a84f2802709dc0fc80150026124c1148be9000e010a00ac015003b00841b98003059219c472e8096802b00541ae8025066a29fc36f83570ada230401382590fce11ac11240158006056c1cf80248027004c00a80370056016c00186df06ba009419a801d06ae23047c28259097e1282013c0030dbe062425f802c803b009400e84e30ad9009600781f904ee2f9c2b6401580260084001815b001e2a1497480b480271b7401580370026009400a8277097e05bc0e493f320ea000a00ac015004a004c01b802f0dba00ac28e8f85094212fc96c80ff020e057a00ac025002600bc0158181000e005494c809e804b004c0108035004d004e015801300423f741b9800305920d142718025001e3d2413080b50f19009628e87e08027138c01984990d4e00dc01786dd0d7200ac28e82b7007228cc01d8003035e4d9c00982b11ea20c5c151808d010e0da40038157067e165401280bd17e6047c0ff8bed06064a5c3cf827100821c9411e8447180d00ee19a8541003500e601b86dd0056) (q (ReplayFast.packedGroup 2 0x1c001800d003d001e011801302ca00041988337066a407401b803d000e00c4128829f063e0024014810b0afe0a02004c013041e1b1c050801a800300240088013001200049a5800a8003003c004801302ca00040cf814d001a0944057830a801f1b7c00e4009801e004c004828b00060834144401f80b6) (ReplayFast.packedGroup 1 0x170002000c1ae800680070084000c0130002000c00a800480070024000c0030032000400982168013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29372 : (runProg 6 (evenMask 217) (s29372,get4 s29372 0) p29372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h79 h86 h95 h96 h106 h112 h116 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29372 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z5324,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,Z6510,Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z7196,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4230,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),Z5583,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2072,Z6776,Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z7359,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4706,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1419 u32 32),(R (R Z5847 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z6925,Z2276,Z2276⟩,⟨(R u95 Z3257 95),Z7646,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z668,(R Z4951 u79 79),Z668,Z668⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨Z2560,(R Z7064 u74 74),Z2560,Z2560⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5407,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1970,Z6638,Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z7234,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u86 Z270 86),Z4390,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1270 121),(R (R Z5692 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6825,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z7408,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4747 u78 78) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1444,Z5986,Z1444,Z1444⟩,⟨Z2328,Z6953,Z2328,Z2328⟩,⟨Z3352,Z7751,Z3352,Z3352⟩⟩,⟨⟨(R Z729 u31 31),(R (R (R Z5029 u48 48) u79 79) u112 112),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1787,Z6276,Z1787,Z1787⟩,⟨Z2665,(R Z7091 u74 74),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1120 86),Z5476,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2005,Z6728,Z2005,Z2005⟩,⟨(R u117 Z2847 117),Z7287,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4510,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,Z5748,Z1315,Z1315⟩,⟨Z2210,Z6874,Z2210,Z2210⟩,⟨(R u64 Z3071 64),Z7441,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z599,(R Z4824 u78 78),Z599,Z599⟩,⟨Z1510,Z6052,Z1510,Z1510⟩,⟨(R u106 Z2379 106),Z6994,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3412⟩,⟨⟨(R u65 Z845 65),(R (R Z5201 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z6338,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2716 116),(R Z7133 u74 74),(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4092 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5553,Z1158,Z1158⟩,⟨Z2027,Z6749,Z2027,Z2027⟩,⟨(R u57 Z2922 57),Z7326,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4657 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1372 95),(R (R Z5818 u48 48) u112 112),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2233,Z6902,Z2233,Z2233⟩,⟨Z3158,Z7480,Z3158,Z3158⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4887 u48 48) u78 78) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z6138 u74 74),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2438,(R Z7042 u74 74),Z2438,Z2438⟩,Z3472⟩,⟨⟨Z938,(R (R Z5278 u48 48) u112 112),Z938,Z938⟩,⟨Z1893,Z6426,Z1893,Z1893⟩,⟨(R u117 Z2739 117),Z7176,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),Z5336,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,Z6554,Z1955,Z1955⟩,⟨(R u117 Z2781 117),Z7204,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5659,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2080 u112 112),Z6782,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2953 57),Z7377,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z514,Z4730,Z514,Z514⟩,⟨(R u96 Z1425 96),(R (R Z5851 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2293 u112 112),Z6933,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3269 64),Z7663,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z672,(R Z4975 u79 79),Z672,Z672⟩,⟨(R u65 Z1700 65),Z6222,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),(R Z7070 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5417,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6658,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7244,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,Z4400,Z302,Z302⟩,⟨(R u121 Z1277 121),(R (R Z5718 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6835,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3029 121),Z7418,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4777 u48 48) u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1471 u31 31),Z6010,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2336,Z6961,Z2336,Z2336⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨Z760,(R Z5035 u79 79),Z760,Z760⟩,⟨Z1803,Z6284,Z1803,Z1803⟩,⟨(R u116 Z2699 116),(R Z7108 u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1124 86),(R (R Z5488 u48 48) u112 112),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2010,(R Z6734 u74 74),Z2010,Z2010⟩,⟨(R u64 Z2879 64),Z7296,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4546,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5790,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2217,(R Z6886 u74 74),Z2217,Z2217⟩,⟨Z3088,Z7450,Z3088,Z3088⟩⟩,⟨⟨Z603,(R Z4855 u78 78),Z603,Z603⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6070,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6998,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3418⟩,⟨⟨Z864,(R (R Z5215 u48 48) u112 112),Z864,Z864⟩,⟨(R u68 Z1853 68),Z6362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7148 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4106 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z5562,Z1165,Z1165⟩,⟨Z2033,Z6760,Z2033,Z2033⟩,⟨(R u57 Z2929 57),Z7333,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4662 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5822 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2237,Z6909,Z2237,Z2237⟩,⟨(R u64 Z3173 64),Z7525,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z656,(R Z4894 u78 78),Z656,Z656⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z6154 u74 74),(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R Z2448 u112 112),(R Z7047 u74 74),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3491⟩,⟨⟨Z964,Z5286,Z964,Z964⟩,⟨(R u117 Z1907 117),Z6450,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z7181,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5383 u48 48) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1962,Z6602,Z1962,Z1962⟩,⟨(R u117 Z2785 117),Z7216,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z225,Z4292,Z225,Z225⟩,⟨(R u96 Z1226 96),Z5681,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6787,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3001 57),Z7385,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z529,(R (R Z4736 u78 78) u79 79),Z529,Z529⟩,⟨Z1430,(R Z5958 u74 74),Z1430,Z1430⟩,⟨Z2318,Z6938,Z2318,Z2318⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z7693,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨Z710,(R (R (R Z4995 u48 48) u79 79) u112 112),Z710,Z710⟩,⟨(R u106 Z1743 106),Z6238,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2634 u52 52),(R Z7075 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),Z5425,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1982,Z6690,Z1982,Z1982⟩,⟨(R u117 Z2833 117),Z7254,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4416,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6844,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u121 Z3039 121),Z7427,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4793 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u95 Z1476 95),Z6020,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2346,Z6976,Z2346,Z2346⟩,⟨Z3376,Z7827,Z3376,Z3376⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z5039 u48 48) u79 79) u112 112),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1814,Z6306,Z1814,Z1814⟩,⟨(R u116 Z2705 116),(R Z7115 u74 74),(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4024 u48 48) u78 78) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1128 86),(R (R Z5492 u48 48) u112 112),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2016,(R Z6738 u74 74),Z2016,Z2016⟩,⟨(R u116 Z2904 116),Z7301,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z361 68),Z4620,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,(R (R Z5799 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2222,(R Z6890 u74 74),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7468,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z615,(R Z4879 u78 78),Z615,Z615⟩,⟨(R u86 Z1535 86),(R Z6102 u74 74),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2414,Z7019,Z2414,Z2414⟩,Z3427⟩,⟨⟨(R u86 Z897 86),Z5250,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6386,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2728 53),(R Z7155 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4118 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R (R Z5566 u48 48) u112 112),Z1178,Z1178⟩,⟨(R Z2054 u48 48),Z6767,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2938 121),Z7340,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1384 95),(R (R Z5839 u48 48) u112 112),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2241,Z6913,Z2241,Z2241⟩,⟨(R (R Z3206 u122 122) u128 128),Z7574,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z660,(R (R (R Z4930 u48 48) u79 79) u112 112),Z660,Z660⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6172,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7055 u74 74),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3500⟩,⟨⟨Z969,(R (R Z5294 u48 48) u112 112),Z969,Z969⟩,⟨(R u117 Z1914 117),Z6470,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z7185,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),(R (R Z5400 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1966,Z6618,Z1966,Z1966⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7224,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4344 u48 48) u112 112),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u57 Z1242 57),(R (R Z5688 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z543,(R (R Z4742 u78 78) u79 79),Z543,Z543⟩,⟨Z1435,Z5972,Z1435,Z1435⟩,⟨Z2322,Z6942,Z2322,Z2322⟩,⟨Z3331,Z7720,Z3331,Z3331⟩⟩,⟨⟨Z718,(R Z5010 u79 79),Z718,Z718⟩,⟨Z1761,Z6256,Z1761,Z1761⟩,⟨(R u116 Z2646 116),(R Z7079 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1115 86),Z5452,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1998,Z6716,Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z7275,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4420,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,(R (R Z5735 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2196,Z6865,Z2196,Z2196⟩,⟨Z3052,Z7434,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4806 u48 48) u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,Z6038,Z1498,Z1498⟩,⟨Z2357,Z6985,Z2357,Z2357⟩,Z3384⟩,⟨⟨Z811,(R Z5047 u79 79),Z811,Z811⟩,⟨(R u4 Z1822 4),Z6326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2710 116),(R Z7124 u74 74),(R u116 Z2710 116),(R u116 Z2710 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4056 u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1151 u31 31),(R (R Z5535 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2023,(R Z6743 u74 74),Z2023,Z2023⟩,⟨(R u57 Z2917 57),Z7310,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4650 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1364 u31 31),Z5807,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2226,(R Z6895 u74 74),Z2226,Z2226⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7474,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4883 u48 48) u78 78) u112 112),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z6118 u74 74),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2418,Z7031,Z2418,Z2418⟩,Z3467⟩,⟨⟨Z914,Z5256,Z914,Z914⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z7167 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4198,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R (R Z5570 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2060,Z6772,Z2060,Z2060⟩,⟨(R u121 Z2942 121),Z7355,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4688,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1394,(R (R Z5843 u48 48) u112 112),Z1394,Z1394⟩,⟨(R (R Z2268 u42 42) u48 48),Z6920,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3211,Z7594,Z3211,Z3211⟩⟩,⟨⟨Z664,(R Z4944 u79 79),Z664,Z664⟩,⟨(R u96 Z1644 96),Z6184,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7060 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3538⟩,⟨⟨(R u4 Z978 4),Z5307,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6484,Z1935,Z1935⟩,⟨(R u117 Z2752 117),Z7191,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),Z5332,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,Z6518,Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z7197,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4246,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z5584,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2077 u112 112),Z6779,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2948 57),Z7371,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4714,Z493,Z493⟩,⟨(R Z1420 u32 32),(R (R Z5848 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z6926,Z2278,Z2278⟩,⟨(R Z3258 u128 128),Z7648,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z669,(R (R (R Z4959 u48 48) u79 79) u112 112),Z669,Z669⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u52 52),(R Z7065 u74 74),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),Z5411,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6640,Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z7235,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4394 u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2163 106),Z6826,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3026 121),Z7411,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4749 u78 78) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5990,Z1447,Z1447⟩,⟨Z2330,Z6955,Z2330,Z2330⟩,⟨Z3353,Z7755,Z3353,Z3353⟩⟩,⟨⟨(R Z730 u31 31),(R Z5032 u79 79),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1797,Z6278,Z1797,Z1797⟩,⟨(R u116 Z2693 116),(R Z7096 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z5481 u48 48) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2007,(R Z6731 u74 74),Z2007,Z2007⟩,⟨(R u117 Z2848 117),Z7293,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4524,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,Z5749,Z1316,Z1316⟩,⟨Z2212,Z6878,Z2212,Z2212⟩,⟨(R Z3076 u52 52),Z7447,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z600,(R Z4825 u78 78),Z600,Z600⟩,⟨Z1519,Z6054,Z1519,Z1519⟩,⟨(R u106 Z2380 106),Z6995,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3413⟩,⟨⟨(R u65 Z849 65),Z5207,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z6340,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2717 116),(R Z7134 u74 74),(R u116 Z2717 116),(R u116 Z2717 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4094 u48 48) u79 79) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u95 Z1160 95),Z5555,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2028,Z6752,Z2028,Z2028⟩,⟨(R u57 Z2926 57),Z7328,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4658 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1373 95),(R (R Z5819 u48 48) u112 112),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2234,Z6905,Z2234,Z2234⟩,⟨(R u64 Z3170 64),Z7483,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z653,(R (R (R Z4888 u48 48) u78 78) u112 112),Z653,Z653⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z6142 u74 74),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2439,(R Z7043 u74 74),Z2439,Z2439⟩,Z3475⟩,⟨⟨Z941,Z5281,Z941,Z941⟩,⟨(R u117 Z1900 117),Z6430,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z7177,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z5339,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z6556,Z1957,Z1957⟩,⟨(R u117 Z2782 117),Z7205,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4272,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5673 u48 48) u112 112),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2081 u112 112),Z6783,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2955 57),Z7379,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,Z4732,Z515,Z515⟩,⟨(R u96 Z1426 96),(R (R Z5852 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,⟨(R u64 Z3275 64),Z7674,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z706,(R Z4976 u79 79),Z706,Z706⟩,⟨Z1706,Z6224,Z1706,Z1706⟩,⟨(R u116 Z2602 116),(R Z7071 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1103 86),Z5419,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1975,Z6662,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z7245,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,Z4406,Z303,Z303⟩,⟨(R u121 Z1279 121),Z5721,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6836,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),Z7420,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4780 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z6014,Z1472,Z1472⟩,⟨Z2342,Z6964,Z2342,Z2342⟩,⟨Z3372,Z7800,Z3372,Z3372⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5036 u48 48) u79 79) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,Z6294,Z1805,Z1805⟩,⟨(R u116 Z2700 116),(R Z7111 u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z5489 u48 48) u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2011,(R Z6735 u74 74),Z2011,Z2011⟩,⟨(R u116 Z2891 116),Z7297,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u4 Z351 4),Z4548,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5794,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2219,(R Z6887 u74 74),Z2219,Z2219⟩,⟨(R u116 Z3098 116),Z7461,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z609,(R (R (R Z4869 u48 48) u78 78) u112 112),Z609,Z609⟩,⟨(R u96 Z1530 96),Z6078,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2401,Z7009,Z2401,Z2401⟩,Z3422⟩,⟨⟨Z873,Z5220,Z873,Z873⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6370,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2724 53),(R Z7149 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4112 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u95 Z1169 95),Z5563,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2036,Z6761,Z2036,Z2036⟩,⟨(R u121 Z2935 121),Z7336,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4664 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5830,Z1377,Z1377⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,⟨(R u64 Z3174 64),Z7527,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z657,(R Z4897 u78 78),Z657,Z657⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z6156 u74 74),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7049 u74 74),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3493⟩,⟨⟨Z966,Z5290,Z966,Z966⟩,⟨(R u117 Z1909 117),Z6454,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z7182,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5390 u48 48) u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7217,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z228,Z4294,Z228,Z228⟩,⟨(R u96 Z1228 96),Z5682,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6788,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),Z7389,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z535,(R (R Z4737 u78 78) u79 79),Z535,Z535⟩,⟨(R u96 Z1431 96),Z5966,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2319,Z6939,Z2319,Z2319⟩,⟨Z3321,Z7694,Z3321,Z3321⟩⟩,⟨⟨Z712,(R Z5003 u79 79),Z712,Z712⟩,⟨(R u106 Z1746 106),Z6246,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2635 u52 52),(R Z7076 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),Z5429,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1984,Z6692,Z1984,Z1984⟩,⟨(R u117 Z2834 117),Z7265,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4417,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1293,(R (R Z5732 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,⟨(R u121 Z3040 121),Z7428,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4795 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,(R Z6030 u74 74),Z1479,Z1479⟩,⟨Z2347,Z6978,Z2347,Z2347⟩,⟨Z3378,Z7837,Z3378,Z3378⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z5040 u48 48) u79 79) u112 112),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1815,Z6310,Z1815,Z1815⟩,⟨(R u116 Z2706 116),(R Z7118 u74 74),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4032 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R (R Z5493 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2018,(R Z6740 u74 74),Z2018,Z2018⟩,⟨(R Z2909 u128 128),Z7302,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4622 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5800 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2223,(R Z6891 u74 74),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7469,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z644,(R Z4880 u78 78),Z644,Z644⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z6106 u74 74),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2415,Z7023,Z2415,Z2415⟩,Z3462⟩,⟨⟨Z899,(R (R Z5251 u48 48) u112 112),Z899,Z899⟩,⟨(R u68 Z1862 68),Z6402,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z7159 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4120 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5567 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2055 u48 48),Z6768,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2939 121),Z7343,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4672 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1385 95),(R (R Z5840 u48 48) u112 112),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2242,Z6914,Z2242,Z2242⟩,⟨(R (R Z3207 u122 122) u128 128),Z7582,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z661,(R Z4932 u79 79),Z661,Z661⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6174,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2507,(R Z7056 u74 74),Z2507,Z2507⟩,Z3501⟩,⟨⟨Z970,(R (R Z5295 u48 48) u112 112),Z970,Z970⟩,⟨(R u117 Z1917 117),Z6474,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z7188,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5401 u48 48) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1967,Z6620,Z1967,Z1967⟩,⟨Z2806,Z7228,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u22 22),Z4362,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u57 Z1248 57),(R (R Z5689 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6819,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z7401,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4743 u78 78) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1436,Z5974,Z1436,Z1436⟩,⟨Z2323,Z6943,Z2323,Z2323⟩,⟨Z3337,Z7727,Z3337,Z3337⟩⟩,⟨⟨Z720,(R (R (R Z5022 u48 48) u79 79) u112 112),Z720,Z720⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨(R u116 Z2648 116),(R Z7083 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3890,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1116 86),(R (R Z5457 u48 48) u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2001,Z6719,Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z7279,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4482,Z334,Z334⟩,⟨Z1302,(R (R Z5736 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2198,Z6866,Z2198,Z2198⟩,⟨(R u64 Z3059 64),Z7438,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4814 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z6040,Z1500,Z1500⟩,⟨Z2358,Z6986,Z2358,Z2358⟩,Z3385⟩,⟨⟨(R u1 Z814 1),(R Z5049 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z6330,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2713 116),(R Z7125 u74 74),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4060 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1153 u31 31),Z5538,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2024,(R Z6744 u74 74),Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z7314,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4652 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1367 u31 31),Z5813,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2228,(R Z6897 u74 74),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7475,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4884 u48 48) u78 78) u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z6122 u74 74),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2419,(R Z7037 u74 74),Z2419,Z2419⟩,Z3469⟩,⟨⟨Z917,(R (R Z5261 u48 48) u112 112),Z917,Z917⟩,⟨(R u53 Z1874 53),Z6410,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7173,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4206,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5571 u48 48) u112 112),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2062,Z6773,Z2062,Z2062⟩,⟨(R u121 Z2943 121),Z7356,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4690,Z461,Z461⟩,⟨Z1398,(R (R Z5844 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u106 Z2270 106),Z6921,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3237 u31 31),Z7619,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z665,(R (R (R Z4945 u48 48) u79 79) u112 112),Z665,Z665⟩,⟨(R u96 Z1646 96),Z6186,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7061 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3539⟩,⟨⟨(R u4 Z982 4),Z5308,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6494,Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z7192,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z5333 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,Z6524,Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z7198,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4248,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),Z5586,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2078 u112 112),Z6780,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2950 57),Z7373,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z500,Z4722,Z500,Z500⟩,⟨(R u96 Z1421 96),(R (R Z5849 u48 48) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2282 106),Z6928,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3265 64),Z7649,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z670,(R Z4971 u79 79),Z670,Z670⟩,⟨(R u1 Z1668 1),Z6214,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),(R Z7068 u74 74),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),Z5413,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6642,Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z7238,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R (R Z4396 u48 48) u112 112),Z281,Z281⟩,⟨(R u121 Z1274 121),Z5697,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2164 106),Z6829,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3027 121),Z7412,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4750 u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u31 31),Z5998,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2332,Z6956,Z2332,Z2332⟩,⟨Z3355,Z7756,Z3355,Z3355⟩⟩,⟨⟨(R Z731 u31 31),(R Z5033 u79 79),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1799,Z6280,Z1799,Z1799⟩,⟨(R u116 Z2694 116),(R Z7101 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1122 86),Z5482,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2008,(R Z6732 u74 74),Z2008,Z2008⟩,⟨Z2859,Z7294,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4526 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,Z5752,Z1319,Z1319⟩,⟨Z2215,(R Z6884 u74 74),Z2215,Z2215⟩,⟨(R u116 Z3086 116),Z7448,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z601,(R (R (R Z4842 u48 48) u78 78) u112 112),Z601,Z601⟩,⟨(R (R Z1522 u22 22) u32 32),Z6062,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2382,Z6996,Z2382,Z2382⟩,Z3415⟩,⟨⟨(R u65 Z851 65),Z5210,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),Z6354,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2718 116),(R Z7145 u74 74),(R u116 Z2718 116),(R u116 Z2718 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4096 u48 48) u79 79) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,Z5557,Z1161,Z1161⟩,⟨Z2029,Z6754,Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z7329,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,(R (R Z4659 u48 48) u112 112),Z384,Z384⟩,⟨(R u95 Z1374 95),(R (R Z5820 u48 48) u112 112),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2235,Z6906,Z2235,Z2235⟩,⟨(R u64 Z3171 64),Z7508,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z654,(R Z4892 u78 78),Z654,Z654⟩,⟨(R u95 Z1592 95),(R Z6146 u74 74),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2441,(R Z7045 u74 74),Z2441,Z2441⟩,Z3488⟩,⟨⟨Z942,Z5283,Z942,Z942⟩,⟨(R u117 Z1903 117),Z6434,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7178,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5356 u48 48) u112 112),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1959,Z6558,Z1959,Z1959⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7211,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4286 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5676,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2082 u112 112),Z6785,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2999,Z7380,Z2999,Z2999⟩⟩,⟨⟨Z517,(R (R Z4734 u78 78) u79 79),Z517,Z517⟩,⟨(R u96 Z1427 96),Z5856,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2306,Z6935,Z2306,Z2306⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7682,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z707,(R Z4977 u79 79),Z707,Z707⟩,⟨Z1712,Z6234,Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z7072 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1105 86),Z5422,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1976,Z6676,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7251,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4412,Z304,Z304⟩,⟨(R u121 Z1280 121),Z5723,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6842,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3037 121),Z7423,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4783 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1473 u31 31),Z6016,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2344,Z6965,Z2344,Z2344⟩,⟨Z3373,Z7805,Z3373,Z3373⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5037 u48 48) u79 79) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨(R u116 Z2701 116),(R Z7112 u74 74),(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4018 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1126 86),(R (R Z5490 u48 48) u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2012,(R Z6736 u74 74),Z2012,Z2012⟩,⟨(R u116 Z2897 116),Z7299,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4596 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5796 u48 48) u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2220,(R Z6888 u74 74),Z2220,Z2220⟩,⟨(R (R Z3101 u122 122) u128 128),Z7462,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z611,(R Z4872 u78 78),Z611,Z611⟩,⟨(R u86 Z1531 86),Z6090,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2412,Z7010,Z2412,Z2412⟩,Z3424⟩,⟨⟨(R Z885 u22 22),(R (R Z5228 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1857 68),Z6374,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z7152 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4114 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u95 Z1172 95),Z5564,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2051 u48 48),Z6764,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2936 121),Z7337,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4666 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1378 95),Z5837,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2239,Z6911,Z2239,Z2239⟩,⟨Z3183,Z7540,Z3183,Z3183⟩⟩,⟨⟨Z658,(R Z4899 u78 78),Z658,Z658⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z6158 u74 74),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7050 u74 74),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3495⟩,⟨⟨Z967,(R (R Z5292 u48 48) u112 112),Z967,Z967⟩,⟨(R u117 Z1911 117),Z6462,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z7183,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5397 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1964,Z6610,Z1964,Z1964⟩,⟨(R u117 Z2787 117),Z7220,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4308,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1235,Z5685,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6789,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3003 57),Z7392,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4739 u78 78) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1432 96),Z5968,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2320,Z6940,Z2320,Z2320⟩,⟨Z3323,Z7709,Z3323,Z3323⟩⟩,⟨⟨Z714,(R (R (R Z5005 u48 48) u79 79) u112 112),Z714,Z714⟩,⟨(R u106 Z1749 106),Z6250,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z7077 u74 74),Z2639,Z2639⟩,Z3578⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),Z5446,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1986,(R Z6713 u74 74),Z1986,Z1986⟩,⟨(R u117 Z2835 117),Z7266,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z330,Z4418,Z330,Z330⟩,⟨Z1296,(R (R Z5733 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2193,Z6859,Z2193,Z2193⟩,⟨(R u121 Z3041 121),Z7430,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4798 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u95 Z1485 95),Z6034,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R (R Z5041 u48 48) u79 79) u112 112),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1816,Z6318,Z1816,Z1816⟩,⟨(R u116 Z2707 116),(R Z7122 u74 74),(R u116 Z2707 116),(R u116 Z2707 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4044 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1132,(R (R Z5525 u48 48) u112 112),Z1132,Z1132⟩,⟨Z2021,(R Z6741 u74 74),Z2021,Z2021⟩,⟨(R u57 Z2914 57),Z7303,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4624 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5801 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2224,(R Z6893 u74 74),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7470,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z645,(R Z4881 u78 78),Z645,Z645⟩,⟨(R u96 Z1539 96),(R Z6110 u74 74),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2416,Z7024,Z2416,Z2416⟩,Z3464⟩,⟨⟨(R u86 Z901 86),Z5252,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6404,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2731 53),(R Z7160 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4190,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5568 u48 48) u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2056 u48 48),Z6769,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2940 121),Z7349,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4674,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1386 95),(R (R Z5841 u48 48) u112 112),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6917,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3208 u128 128),Z7591,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z662,(R Z4933 u79 79),Z662,Z662⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6176,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7057 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨(R u4 Z973 4),(R (R Z5296 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6478,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7189,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5402 u48 48) u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z7230,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4364,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u121 Z1265 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z7405,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R (R Z4744 u48 48) u78 78) u79 79) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1438 96),Z5978,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2325,Z6949,Z2325,Z2325⟩,⟨Z3339,Z7742,Z3339,Z3339⟩⟩,⟨⟨Z723,(R Z5025 u79 79),Z723,Z723⟩,⟨Z1773,Z6270,Z1773,Z1773⟩,⟨(R u116 Z2649 116),(R Z7087 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3892,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1118 86),Z5473,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2002,Z6721,Z2002,Z2002⟩,⟨(R u117 Z2845 117),Z7280,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4486 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R (R Z5737 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2200,Z6870,Z2200,Z2200⟩,⟨(R u64 Z3064 64),Z7439,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1506,Z6042,Z1506,Z1506⟩,⟨Z2368,Z6988,Z2368,Z2368⟩,Z3386⟩,⟨⟨(R u65 Z840 65),(R Z5052 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6334,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2714 116),(R Z7131 u74 74),(R u116 Z2714 116),(R u116 Z2714 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4066 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1154 u31 31),Z5540,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2025,(R Z6745 u74 74),Z2025,Z2025⟩,⟨(R u57 Z2920 57),Z7321,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4654 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u95 Z1368 95),Z5816,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2230,(R Z6898 u74 74),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7476,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4885 u48 48) u78 78) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z6126 u74 74),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2420,(R Z7038 u74 74),Z2420,Z2420⟩,Z3470⟩,⟨⟨Z928,Z5264,Z928,Z928⟩,⟨(R u53 Z1879 53),Z6418,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z7174,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4226 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5576,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2066,Z6774,Z2066,Z2066⟩,⟨(R u121 Z2944 121),Z7357,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4702,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1415 u32 32),(R (R Z5845 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2271 106),Z6922,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u95 Z3255 95),Z7620,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z666,(R Z4949 u79 79),Z666,Z666⟩,⟨(R u96 Z1649 96),Z6194,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7062 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩,⟨⟨(R u4 Z984 4),Z5312,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,Z6502,Z1939,Z1939⟩,⟨(R u53 Z2755 53),Z7194,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z5334,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨(R u117 Z2780 117),Z7199,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4250,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),(R (R Z5656 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2079,Z6781,Z2079,Z2079⟩,⟨(R u57 Z2951 57),Z7374,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨Z1424,(R (R Z5850 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u106 Z2284 106),Z6929,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3266 64),Z7661,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z671,(R (R (R Z4972 u48 48) u79 79) u112 112),Z671,Z671⟩,⟨(R u65 Z1689 65),Z6218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z7069 u74 74),Z2585,Z2585⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z5416,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6644,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z7242,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,Z4398,Z301,Z301⟩,⟨(R u121 Z1276 121),Z5717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2173 106),Z6833,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),Z7417,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4773 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1470 u31 31),Z6006,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2334,Z6960,Z2334,Z2334⟩,⟨Z3357,Z7763,Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z5034 u79 79),Z758,Z758⟩,⟨Z1802,Z6282,Z1802,Z1802⟩,⟨(R u116 Z2697 116),(R Z7107 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3992 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1123 86),Z5486,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2009,(R Z6733 u74 74),Z2009,Z2009⟩,⟨(R u64 Z2868 64),Z7295,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4528 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u122 122),(R (R Z5789 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2216,(R Z6885 u74 74),Z2216,Z2216⟩,⟨(R u116 Z3087 116),Z7449,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z602,(R (R (R Z4852 u48 48) u78 78) u112 112),Z602,Z602⟩,⟨(R u96 Z1527 96),Z6069,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2391 106),Z6997,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3417⟩,⟨⟨Z859,Z5214,Z859,Z859⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z7146 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4104 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u95 Z1163 95),(R (R Z5559 u48 48) u112 112),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7332,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R Z4660 u48 48) u112 112),Z387,Z387⟩,⟨Z1375,(R (R Z5821 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2236,Z6907,Z2236,Z2236⟩,⟨(R u64 Z3172 64),Z7516,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z655,(R Z4893 u78 78),Z655,Z655⟩,⟨(R u95 Z1594 95),(R Z6150 u74 74),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2444,(R Z7046 u74 74),Z2444,Z2444⟩,Z3489⟩,⟨⟨Z958,(R (R Z5285 u48 48) u112 112),Z958,Z958⟩,⟨(R u117 Z1905 117),Z6440,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z7180,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R (R Z5366 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z6560,Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z7212,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1224 86),(R (R Z5680 u48 48) u112 112),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2095 57),Z6786,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),Z7384,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z518,(R (R Z4735 u78 78) u79 79),Z518,Z518⟩,⟨Z1429,Z5868,Z1429,Z1429⟩,⟨Z2316,Z6936,Z2316,Z2316⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7691,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z709,(R Z4978 u79 79),Z709,Z709⟩,⟨(R Z1734 u42 42),Z6236,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R Z7074 u74 74),Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1107 86),(R (R Z5424 u48 48) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1977,Z6678,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z7253,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z317,Z4414,Z317,Z317⟩,⟨Z1282,(R (R Z5725 u48 48) u112 112),Z1282,Z1282⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6843,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 Z3038 121),Z7424,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4792 u48 48) u78 78) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1474 95),Z6018,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2345,Z6972,Z2345,Z2345⟩,⟨Z3375,Z7812,Z3375,Z3375⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R (R Z5038 u48 48) u79 79) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨(R u116 Z2703 116),(R Z7114 u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4022 u48 48) u78 78) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1127 86),(R (R Z5491 u48 48) u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2013,(R Z6737 u74 74),Z2013,Z2013⟩,⟨(R u116 Z2898 116),Z7300,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u4 Z353 4),Z4616,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5798 u48 48) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2221,(R Z6889 u74 74),Z2221,Z2221⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨Z613,(R (R (R Z4876 u48 48) u78 78) u112 112),Z613,Z613⟩,⟨Z1533,Z6092,Z1533,Z1533⟩,⟨Z2413,Z7013,Z2413,Z2413⟩,Z3425⟩,⟨⟨(R u86 Z895 86),Z5233,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),Z6378,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),(R Z7154 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4116 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u95 Z1175 95),Z5565,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2052 u48 48),Z6766,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),Z7339,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4668 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1379 95),(R (R Z5838 u48 48) u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2240,Z6912,Z2240,Z2240⟩,⟨(R (R Z3205 u122 122) u128 128),Z7554,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z659,(R Z4903 u78 78),Z659,Z659⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6170,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7053 u74 74),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3498⟩,⟨⟨Z968,(R (R Z5293 u48 48) u112 112),Z968,Z968⟩,⟨(R u117 Z1913 117),Z6466,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z7184,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R (R Z5399 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z6614,Z1965,Z1965⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7222,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z250,(R (R Z4342 u48 48) u112 112),Z250,Z250⟩,⟨(R u57 Z1239 57),(R (R Z5687 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6790,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),Z7399,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4740 u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),Z5970,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2321,Z6941,Z2321,Z2321⟩,⟨Z3327,Z7719,Z3327,Z3327⟩⟩,⟨⟨Z716,(R Z5008 u79 79),Z716,Z716⟩,⟨(R u106 Z1755 106),Z6254,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2645 116),(R Z7078 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5447 u48 48) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1995,Z6715,Z1995,Z1995⟩,⟨(R u117 Z2836 117),Z7272,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4419,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R (R Z5734 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2194,Z6860,Z2194,Z2194⟩,⟨Z3050,Z7431,Z3050,Z3050⟩⟩,⟨⟨(R u68 Z581 68),(R Z4805 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u95 Z1487 95),Z6036,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2356,Z6982,Z2356,Z2356⟩,Z3382⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5046 u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R u116 Z2709 116),(R Z7123 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4046 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,Z5526,Z1135,Z1135⟩,⟨Z2022,(R Z6742 u74 74),Z2022,Z2022⟩,⟨(R u57 Z2916 57),Z7304,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4644,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1363 u31 31),Z5806,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2225,(R Z6894 u74 74),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7471,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4882 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z6114 u74 74),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2417,Z7028,Z2417,Z2417⟩,Z3465⟩,⟨⟨(R u86 Z908 86),Z5254,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6406,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2732 53),(R Z7163 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4194,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5569 u48 48) u112 112),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2059,Z6771,Z2059,Z2059⟩,⟨(R u121 Z2941 121),Z7350,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5842 u48 48) u112 112),Z1391,Z1391⟩,⟨(R Z2266 u42 42),Z6919,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3209 u122 122),Z7593,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z663,(R Z4938 u79 79),Z663,Z663⟩,⟨(R u96 Z1643 96),Z6178,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7058 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3521⟩,⟨⟨(R u4 Z976 4),(R (R Z5297 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1929,Z6482,Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z7190,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5406,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z7232,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4378,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1268 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z7407,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R (R Z4746 u78 78) u79 79),Z546,Z546⟩,⟨(R u96 Z1439 96),Z5982,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2326,Z6952,Z2326,Z2326⟩,⟨Z3341,Z7745,Z3341,Z3341⟩⟩,⟨⟨(R Z728 u31 31),(R Z5027 u79 79),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1782,Z6272,Z1782,Z1782⟩,⟨Z2658,(R Z7089 u74 74),Z2658,Z2658⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z5474 u48 48) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2003,Z6727,Z2003,Z2003⟩,⟨(R u117 Z2846 117),Z7284,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4488 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,Z5742,Z1310,Z1310⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨Z3068,Z7440,Z3068,Z3068⟩⟩,⟨⟨(R Z595 u74 74),(R Z4822 u78 78),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1507,Z6044,Z1507,Z1507⟩,⟨(R (R Z2374 u42 42) u48 48),Z6989,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3388⟩,⟨⟨(R u65 Z843 65),(R Z5053 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z6336,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2715 116),(R Z7132 u74 74),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4080 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1155 u31 31),(R (R Z5552 u48 48) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2026,Z6748,Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z7322,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4656 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,(R (R Z5817 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2232,Z6901,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7479,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4886 u48 48) u78 78) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z6130 u74 74),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2421,(R Z7041 u74 74),Z2421,Z2421⟩,Z3471⟩,⟨⟨Z935,Z5277,Z935,Z935⟩,⟨(R u53 Z1885 53),Z6422,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z7175,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4228 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1211 86),Z5582,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2068,Z6775,Z2068,Z2068⟩,⟨(R (R u121 Z2945 121) u122 122),Z7358,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z464 u42 42),Z4704,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1418,(R (R Z5846 u48 48) u112 112),Z1418,Z1418⟩,⟨(R u106 Z2272 106),Z6924,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u95 Z3256 95),Z7639,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z667,(R Z4950 u79 79),Z667,Z667⟩,⟨(R (R u96 Z1658 96) u128 128),Z6202,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7063 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3542⟩,⟨⟨(R u4 Z987 4),(R (R Z5320 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z6506,Z1942,Z1942⟩,⟨(R u53 Z2756 53),Z7195,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29372 ok29372)
